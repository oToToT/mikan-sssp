; Unverified host adapter for the extracted 1024-bit solver.
declare ptr @calloc(i64, i64)
declare void @free(ptr)
declare void @isabelle_llvm_free(ptr)
%arc = type { i1024, { i1024, i1024 } }
%result = type { { i1024, { ptr, ptr } }, { i1024, ptr } }
declare %result @mikan_witness({ i1024, { i1024, { i1024, ptr } } })

define i32 @mikan_run_i64(i64 %n, i64 %m, i64 %src, ptr %arcs,
                         ptr %tag, ptr %marks, ptr %labels, ptr %length, ptr %cycle) {
entry:
  %empty = icmp eq i64 %m, 0
  br i1 %empty, label %pack, label %check_size
check_size:
  %stride = add i64 0, ptrtoint (
      ptr getelementptr ({ i1024, { i1024, i1024 } }, ptr null, i64 1) to i64)
  %limit = udiv i64 9223372036854775807, %stride
  %fits = icmp ule i64 %m, %limit
  br i1 %fits, label %allocate, label %no_mem
allocate:
  %storage = call ptr @calloc(i64 %m, i64 %stride)
  %null = icmp eq ptr %storage, null
  br i1 %null, label %no_mem, label %pack
no_mem:
  ret i32 2
pack:
  %mem = phi ptr [ null, %entry ], [ %storage, %allocate ]
  br label %loop
loop:
  %i = phi i64 [ 0, %pack ], [ %next, %arc ]
  %done = icmp eq i64 %i, %m
  br i1 %done, label %solve, label %arc
arc:
  %p = getelementptr { i64, i64, i64 }, ptr %arcs, i64 %i
  %row = load { i64, i64, i64 }, ptr %p
  %u = extractvalue { i64, i64, i64 } %row, 0
  %v = extractvalue { i64, i64, i64 } %row, 1
  %w = extractvalue { i64, i64, i64 } %row, 2
  %a = zext i64 %u to i1024
  %b = zext i64 %v to i1024
  %c = sext i64 %w to i1024
  %abc0 = insertvalue { i1024, { i1024, i1024 } } undef, i1024 %a, 0
  %abc1 = insertvalue { i1024, { i1024, i1024 } } %abc0, i1024 %b, 1, 0
  %abc2 = insertvalue { i1024, { i1024, i1024 } } %abc1, i1024 %c, 1, 1
  %dst = getelementptr { i1024, { i1024, i1024 } }, ptr %mem, i64 %i
  store { i1024, { i1024, i1024 } } %abc2, ptr %dst
  %next = add i64 %i, 1
  br label %loop
solve:
  %nw = zext i64 %n to i1024
  %mw = zext i64 %m to i1024
  %sw = zext i64 %src to i1024
  %a0 = insertvalue { i1024, { i1024, { i1024, ptr } } } undef, i1024 %nw, 0
  %a1 = insertvalue { i1024, { i1024, { i1024, ptr } } } %a0, i1024 %mw, 1, 0
  %a2 = insertvalue { i1024, { i1024, { i1024, ptr } } } %a1, i1024 %sw, 1, 1, 0
  %a3 = insertvalue { i1024, { i1024, { i1024, ptr } } } %a2, ptr %mem, 1, 1, 1
  %out = call %result @mikan_witness({ i1024, { i1024, { i1024, ptr } } } %a3)
  call void @free(ptr %mem)
  %r = extractvalue %result %out, 0
  %kw = extractvalue %result %out, 1, 0
  %zs = extractvalue %result %out, 1, 1
  %tagw = extractvalue { i1024, { ptr, ptr } } %r, 0
  %tag64 = trunc i1024 %tagw to i64
  %bits = extractvalue { i1024, { ptr, ptr } } %r, 1, 0
  %dist = extractvalue { i1024, { ptr, ptr } } %r, 1, 1
  %ktest = icmp ule i1024 %kw, %nw
  %mtest = icmp ule i1024 %kw, %mw
  %ttest = icmp ule i1024 %tagw, 3
  %fits_n_m = and i1 %ktest, %mtest
  %valid = and i1 %fits_n_m, %ttest
  br i1 %valid, label %unpack, label %unexpected
unexpected:
  call void @mikan_free_result(ptr %bits, ptr %dist, ptr %zs)
  ret i32 3
unpack:
  %k = trunc i1024 %kw to i64
  store i64 %k, ptr %length
  store ptr %zs, ptr %cycle
  store i64 %tag64, ptr %tag
  store ptr %bits, ptr %marks
  store ptr %dist, ptr %labels
  ret i32 0
}

define i32 @mikan_get_mark(ptr %marks, i64 %i) {
  %p = getelementptr i1, ptr %marks, i64 %i
  %b = load i1, ptr %p
  %r = zext i1 %b to i32
  ret i32 %r
}

define i64 @mikan_get_limb(ptr %labels, i64 %i, i32 %k) {
  %p = getelementptr i1024, ptr %labels, i64 %i
  %v = load i1024, ptr %p
  %kw = zext i32 %k to i1024
  %shift = shl i1024 %kw, 6
  %v2 = lshr i1024 %v, %shift
  %r = trunc i1024 %v2 to i64
  ret i64 %r
}

define void @mikan_cycle_edge(ptr %cycle, i64 %i, ptr %dst) {
  %p = getelementptr %arc, ptr %cycle, i64 %i
  %row = load %arc, ptr %p
  %a = extractvalue %arc %row, 0
  %b = extractvalue %arc %row, 1, 0
  %c = extractvalue %arc %row, 1, 1
  ; A witness contains original input triples. Check this narrowing as well.
  %u = trunc i1024 %a to i64
  %v = trunc i1024 %b to i64
  %w = trunc i1024 %c to i64
  %ua = zext i64 %u to i1024
  %vb = zext i64 %v to i1024
  %wc = sext i64 %w to i1024
  %ufit = icmp eq i1024 %ua, %a
  %vfit = icmp eq i1024 %vb, %b
  %wfit = icmp eq i1024 %wc, %c
  %verts = and i1 %ufit, %vfit
  %fits = and i1 %verts, %wfit
  br i1 %fits, label %ok, label %unexpected
unexpected:
  call void @llvm.trap()
  unreachable
ok:
  %r0 = insertvalue { i64, i64, i64 } undef, i64 %u, 0
  %r1 = insertvalue { i64, i64, i64 } %r0, i64 %v, 1
  %r2 = insertvalue { i64, i64, i64 } %r1, i64 %w, 2
  store { i64, i64, i64 } %r2, ptr %dst
  ret void
}

declare void @llvm.trap() noreturn

define void @mikan_free_result(ptr %marks, ptr %labels, ptr %cycle) {
  call void @isabelle_llvm_free(ptr %marks)
  call void @isabelle_llvm_free(ptr %labels)
  call void @isabelle_llvm_free(ptr %cycle)
  ret void
}
