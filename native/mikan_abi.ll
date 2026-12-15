; Unverified adapter between 64-bit C values and the exported 512-bit solver.
; The solver takes one aggregate argument and returns one aggregate, which C
; cannot pass portably. Everything here is plain data movement and checked
; narrowing; the checks of the input class are in mikan_lib.c.
declare ptr @calloc(i64, i64)
declare void @free(ptr)
declare void @isabelle_llvm_free(ptr)
%arc = type { i512, { i512, i512 } }
%result = type { { i512, { ptr, ptr } }, { i512, ptr } }
declare %result @mikan_witness({ i512, { i512, { i512, ptr } } })

; Returns 0 on success, 2 if the arcs cannot be widened for lack of memory and
; 3 if the tag or the cycle length is out of range.
define i32 @mikan_run(i64 %n, i64 %m, i64 %src, ptr %arcs,
                      ptr %tag, ptr %marks, ptr %labels, ptr %length, ptr %cycle) {
entry:
  %empty = icmp eq i64 %m, 0
  br i1 %empty, label %pack, label %allocate
allocate:
  %stride = add i64 0, ptrtoint (ptr getelementptr (%arc, ptr null, i64 1) to i64)
  %storage = call ptr @calloc(i64 %m, i64 %stride)
  %null = icmp eq ptr %storage, null
  br i1 %null, label %no_mem, label %pack
no_mem:
  ret i32 2
pack:
  %mem = phi ptr [ null, %entry ], [ %storage, %allocate ]
  br label %loop
loop:
  %i = phi i64 [ 0, %pack ], [ %next, %widen ]
  %done = icmp eq i64 %i, %m
  br i1 %done, label %solve, label %widen
widen:
  %p = getelementptr { i64, i64, i64 }, ptr %arcs, i64 %i
  %row = load { i64, i64, i64 }, ptr %p
  %u = extractvalue { i64, i64, i64 } %row, 0
  %v = extractvalue { i64, i64, i64 } %row, 1
  %w = extractvalue { i64, i64, i64 } %row, 2
  %a = zext i64 %u to i512
  %b = zext i64 %v to i512
  %c = sext i64 %w to i512
  %abc0 = insertvalue %arc undef, i512 %a, 0
  %abc1 = insertvalue %arc %abc0, i512 %b, 1, 0
  %abc2 = insertvalue %arc %abc1, i512 %c, 1, 1
  %dst = getelementptr %arc, ptr %mem, i64 %i
  store %arc %abc2, ptr %dst
  %next = add i64 %i, 1
  br label %loop
solve:
  %nw = zext i64 %n to i512
  %mw = zext i64 %m to i512
  %sw = zext i64 %src to i512
  %a0 = insertvalue { i512, { i512, { i512, ptr } } } undef, i512 %nw, 0
  %a1 = insertvalue { i512, { i512, { i512, ptr } } } %a0, i512 %mw, 1, 0
  %a2 = insertvalue { i512, { i512, { i512, ptr } } } %a1, i512 %sw, 1, 1, 0
  %a3 = insertvalue { i512, { i512, { i512, ptr } } } %a2, ptr %mem, 1, 1, 1
  %out = call %result @mikan_witness({ i512, { i512, { i512, ptr } } } %a3)
  call void @free(ptr %mem)
  %r = extractvalue %result %out, 0
  %kw = extractvalue %result %out, 1, 0
  %zs = extractvalue %result %out, 1, 1
  %tagw = extractvalue { i512, { ptr, ptr } } %r, 0
  %bits = extractvalue { i512, { ptr, ptr } } %r, 1, 0
  %dist = extractvalue { i512, { ptr, ptr } } %r, 1, 1
  %ktest = icmp ule i512 %kw, %nw
  %mtest = icmp ule i512 %kw, %mw
  %ttest = icmp ule i512 %tagw, 3
  %fits_n_m = and i1 %ktest, %mtest
  %valid = and i1 %fits_n_m, %ttest
  br i1 %valid, label %unpack, label %unexpected
unexpected:
  call void @mikan_free_result(ptr %bits, ptr %dist, ptr %zs)
  ret i32 3
unpack:
  %k = trunc i512 %kw to i64
  %tag64 = trunc i512 %tagw to i64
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

; Stores label i as a 64-bit integer. Returns 1 if that loses nothing.
define i32 @mikan_get_label(ptr %labels, i64 %i, ptr %dst) {
  %p = getelementptr i512, ptr %labels, i64 %i
  %v = load i512, ptr %p
  %t = trunc i512 %v to i64
  %back = sext i64 %t to i512
  %fits = icmp eq i512 %back, %v
  store i64 %t, ptr %dst
  %r = zext i1 %fits to i32
  ret i32 %r
}

; Stores arc i of the cycle as 64-bit fields. Returns 1 if that loses nothing.
define i32 @mikan_get_cycle_arc(ptr %cycle, i64 %i, ptr %dst) {
  %p = getelementptr %arc, ptr %cycle, i64 %i
  %row = load %arc, ptr %p
  %a = extractvalue %arc %row, 0
  %b = extractvalue %arc %row, 1, 0
  %c = extractvalue %arc %row, 1, 1
  %u = trunc i512 %a to i64
  %v = trunc i512 %b to i64
  %w = trunc i512 %c to i64
  %ua = zext i64 %u to i512
  %vb = zext i64 %v to i512
  %wc = sext i64 %w to i512
  %ufit = icmp eq i512 %ua, %a
  %vfit = icmp eq i512 %vb, %b
  %wfit = icmp eq i512 %wc, %c
  %verts = and i1 %ufit, %vfit
  %fits = and i1 %verts, %wfit
  %r0 = insertvalue { i64, i64, i64 } undef, i64 %u, 0
  %r1 = insertvalue { i64, i64, i64 } %r0, i64 %v, 1
  %r2 = insertvalue { i64, i64, i64 } %r1, i64 %w, 2
  store { i64, i64, i64 } %r2, ptr %dst
  %r = zext i1 %fits to i32
  ret i32 %r
}

define void @mikan_free_result(ptr %marks, ptr %labels, ptr %cycle) {
  call void @isabelle_llvm_free(ptr %marks)
  call void @isabelle_llvm_free(ptr %labels)
  call void @isabelle_llvm_free(ptr %cycle)
  ret void
}
