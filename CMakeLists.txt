cmake_minimum_required(VERSION 3.16)

project(mikan LANGUAGES CXX)

include(CTest)

function(mikan_enable_warnings target)
    if(MSVC)
        target_compile_options(${target} PRIVATE /W4 /permissive-)
    else()
        target_compile_options(${target} PRIVATE -Wall -Wextra -Wpedantic)
    endif()
endfunction()

# The hand-written C++ solver: the entry points of mikan::reference and one
# module per split in src/reference.
set(mikan_reference_sources src/mikan.cpp
    src/reference/graph.cpp src/reference/cycle.cpp src/reference/scaling.cpp
    src/reference/staged.cpp src/reference/band.cpp src/reference/multilevel.cpp
    src/reference/deep.cpp src/reference/batch.cpp)

add_library(mikan src/bellman_ford.cpp)
target_include_directories(mikan PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}/include")
target_compile_features(mikan PUBLIC cxx_std_17)
set_target_properties(mikan PROPERTIES CXX_EXTENSIONS OFF)
mikan_enable_warnings(mikan)

# The LLVM program exported from the proof (native/README.md), checked in so
# that building it needs no Isabelle. Only Clang compiles LLVM IR, so other
# compilers skip it by default.
set(mikan_verified_default OFF)
if(CMAKE_CXX_COMPILER_ID MATCHES "Clang")
    set(mikan_verified_default ON)
endif()
option(MIKAN_VERIFIED "Build and test the Isabelle-verified LLVM code" ${mikan_verified_default})

if(MIKAN_VERIFIED)
    enable_language(C)
    # Isabelle-LLVM writes an x86-64 Linux target into every module; Clang
    # replaces its triple and data layout with the host's. The proofs depend on
    # neither.
    execute_process(COMMAND "${CMAKE_CXX_COMPILER}" -print-target-triple
                    OUTPUT_VARIABLE mikan_host_triple OUTPUT_STRIP_TRAILING_WHITESPACE)
    set(mikan_native "${CMAKE_CURRENT_SOURCE_DIR}/native")
    set(mikan_ir_objects)
    foreach(module generated/mikan_witness mikan_abi)
        get_filename_component(name "${module}" NAME)
        set(object "${CMAKE_CURRENT_BINARY_DIR}/verified/${name}.o")
        add_custom_command(
            OUTPUT "${object}"
            COMMAND "${CMAKE_COMMAND}" -E make_directory "${CMAKE_CURRENT_BINARY_DIR}/verified"
            COMMAND "${CMAKE_CXX_COMPILER}" -x ir -c -O2 -fPIC --target=${mikan_host_triple}
                    -Wno-override-module "${mikan_native}/${module}.ll" -o "${object}"
            DEPENDS "${mikan_native}/${module}.ll"
            COMMENT "Compiling LLVM IR ${module}.ll"
            VERBATIM)
        list(APPEND mikan_ir_objects "${object}")
    endforeach()
    set_source_files_properties(${mikan_ir_objects} PROPERTIES EXTERNAL_OBJECT TRUE GENERATED TRUE)

    # The solver with its C interface native/mikan.h.
    add_library(mikan_verified STATIC ${mikan_ir_objects}
        "${mikan_native}/mikan_lib.c" "${mikan_native}/mikan_runtime.c")
    target_include_directories(mikan_verified PUBLIC "${mikan_native}")
    target_sources(mikan PRIVATE src/verified.cpp)
    target_link_libraries(mikan PUBLIC mikan_verified)

    # The hand-written C++ solver, for tests and benchmarks only.
    add_library(mikan_reference ${mikan_reference_sources})
    target_include_directories(mikan_reference PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/src")
    target_compile_definitions(mikan_reference PRIVATE MIKAN_USE_VERIFIED=1)
    target_link_libraries(mikan_reference PUBLIC mikan)
    mikan_enable_warnings(mikan_reference)
else()
    # Without Clang the public functions run the hand-written C++ solver.
    target_sources(mikan PRIVATE ${mikan_reference_sources})
    target_include_directories(mikan PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/src")
    add_library(mikan_reference ALIAS mikan)
endif()

if(BUILD_TESTING)
    # GoogleTest from `nix build .#googletest -o tools/googletest`, compiled
    # here with the project's compiler, or else an installed package.
    set(MIKAN_GOOGLETEST_DIR "${CMAKE_CURRENT_SOURCE_DIR}/tools/googletest"
        CACHE PATH "GoogleTest source tree")
    if(EXISTS "${MIKAN_GOOGLETEST_DIR}/CMakeLists.txt")
        set(BUILD_GMOCK OFF CACHE BOOL "" FORCE)
        set(INSTALL_GTEST OFF CACHE BOOL "" FORCE)
        add_subdirectory("${MIKAN_GOOGLETEST_DIR}" "${CMAKE_CURRENT_BINARY_DIR}/googletest"
                         EXCLUDE_FROM_ALL)
    else()
        find_package(GTest REQUIRED)
    endif()
    include(GoogleTest)

    # The test main turns on the solver's self checks (Scaling::self_checks).
    add_library(mikan_test_main STATIC tests/test_main.cpp)
    target_include_directories(mikan_test_main PUBLIC src)
    target_link_libraries(mikan_test_main PUBLIC mikan_reference GTest::gtest)

    add_executable(mikan_test tests/mikan_test.cpp tests/scaling_test.cpp
        tests/staged_test.cpp tests/band_test.cpp tests/deep_test.cpp tests/batch_test.cpp)
    target_link_libraries(mikan_test PRIVATE mikan_test_main)
    mikan_enable_warnings(mikan_test)
    gtest_discover_tests(mikan_test DISCOVERY_TIMEOUT 60)

    if(MIKAN_VERIFIED)
        # Against Bellman-Ford and its variants. MIKAN_DUONG_DIR adds a direct
        # implementation of arXiv:2609.05590 as another column.
        add_executable(benchmark_practical EXCLUDE_FROM_ALL tests/benchmark_practical.cpp)
        target_link_libraries(benchmark_practical PRIVATE mikan_reference)
        mikan_enable_warnings(benchmark_practical)
        set(MIKAN_DUONG_DIR "" CACHE PATH "Source tree of an implementation of arXiv:2609.05590 (optional)")
        if(MIKAN_DUONG_DIR)
            add_library(mikan_duong STATIC EXCLUDE_FROM_ALL "${MIKAN_DUONG_DIR}/src/negsssp.cpp")
            target_include_directories(mikan_duong PUBLIC "${MIKAN_DUONG_DIR}/src")
            target_compile_features(mikan_duong PUBLIC cxx_std_20)
            target_link_libraries(benchmark_practical PRIVATE mikan_duong)
            target_compile_definitions(benchmark_practical PRIVATE MIKAN_DUONG=1)
        endif()

        # Optional SEA 2025 solver on the fully reachable paper inputs.
        set(MIKAN_CASSIS_DIR "" CACHE PATH "Checkout of PaoloLRinaldi/negative_weight_SSSP (optional)")
        if(MIKAN_CASSIS_DIR)
            set(cassis_src "${MIKAN_CASSIS_DIR}/src")
            add_library(mikan_cassis STATIC EXCLUDE_FROM_ALL tests/cassis_benchmark.cpp
                "${cassis_src}/algorithms.cpp" "${cassis_src}/bcf.cpp" "${cassis_src}/config.cpp"
                "${cassis_src}/gor.cpp" "${cassis_src}/graph.cpp")
            target_include_directories(mikan_cassis PRIVATE include "${cassis_src}")
            target_compile_features(mikan_cassis PRIVATE cxx_std_20)
            target_link_libraries(benchmark_practical PRIVATE mikan_cassis)
            target_compile_definitions(benchmark_practical PRIVATE MIKAN_CASSIS=1)
        endif()

        add_executable(benchmark_staged_queue EXCLUDE_FROM_ALL tests/benchmark_staged_queue.cpp)
        target_include_directories(benchmark_staged_queue PRIVATE src)
        target_compile_features(benchmark_staged_queue PRIVATE cxx_std_17)
        mikan_enable_warnings(benchmark_staged_queue)

        add_executable(verified_solver_test tests/verified_solver_test.cpp)
        target_link_libraries(verified_solver_test PRIVATE mikan_test_main)
        mikan_enable_warnings(verified_solver_test)
        gtest_discover_tests(verified_solver_test DISCOVERY_TIMEOUT 60)
    endif()
endif()
