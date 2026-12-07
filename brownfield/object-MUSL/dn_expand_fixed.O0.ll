; ModuleID = 'dn_expand_fixed.c'
source_filename = "dn_expand_fixed.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @__dn_expand(ptr noundef %base, ptr noundef %end, ptr noundef %src, ptr noundef %dest, i32 noundef %space) #0 !dbg !10 {
entry:
  %retval = alloca i32, align 4
  %base.addr = alloca ptr, align 8
  %end.addr = alloca ptr, align 8
  %src.addr = alloca ptr, align 8
  %dest.addr = alloca ptr, align 8
  %space.addr = alloca i32, align 4
  %p = alloca ptr, align 8
  %dend = alloca ptr, align 8
  %len = alloca i32, align 4
  %i = alloca i32, align 4
  %j = alloca i32, align 4
  store ptr %base, ptr %base.addr, align 8
    #dbg_declare(ptr %base.addr, !20, !DIExpression(), !21)
  store ptr %end, ptr %end.addr, align 8
    #dbg_declare(ptr %end.addr, !22, !DIExpression(), !23)
  store ptr %src, ptr %src.addr, align 8
    #dbg_declare(ptr %src.addr, !24, !DIExpression(), !25)
  store ptr %dest, ptr %dest.addr, align 8
    #dbg_declare(ptr %dest.addr, !26, !DIExpression(), !27)
  store i32 %space, ptr %space.addr, align 4
    #dbg_declare(ptr %space.addr, !28, !DIExpression(), !29)
    #dbg_declare(ptr %p, !30, !DIExpression(), !31)
  %0 = load ptr, ptr %src.addr, align 8, !dbg !32
  store ptr %0, ptr %p, align 8, !dbg !31
    #dbg_declare(ptr %dend, !33, !DIExpression(), !34)
  %1 = load ptr, ptr %dest.addr, align 8, !dbg !35
  %2 = load i32, ptr %space.addr, align 4, !dbg !36
  %cmp = icmp sgt i32 %2, 254, !dbg !37
  br i1 %cmp, label %cond.true, label %cond.false, !dbg !36

cond.true:                                        ; preds = %entry
  br label %cond.end, !dbg !36

cond.false:                                       ; preds = %entry
  %3 = load i32, ptr %space.addr, align 4, !dbg !38
  br label %cond.end, !dbg !36

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ 254, %cond.true ], [ %3, %cond.false ], !dbg !36
  %idx.ext = sext i32 %cond to i64, !dbg !39
  %add.ptr = getelementptr inbounds i8, ptr %1, i64 %idx.ext, !dbg !39
  store ptr %add.ptr, ptr %dend, align 8, !dbg !34
    #dbg_declare(ptr %len, !40, !DIExpression(), !41)
  store i32 -1, ptr %len, align 4, !dbg !41
    #dbg_declare(ptr %i, !42, !DIExpression(), !43)
    #dbg_declare(ptr %j, !44, !DIExpression(), !45)
  %4 = load ptr, ptr %p, align 8, !dbg !46
  %5 = load ptr, ptr %end.addr, align 8, !dbg !48
  %cmp1 = icmp eq ptr %4, %5, !dbg !49
  br i1 %cmp1, label %if.then, label %lor.lhs.false, !dbg !50

lor.lhs.false:                                    ; preds = %cond.end
  %6 = load ptr, ptr %p, align 8, !dbg !51
  %7 = load i8, ptr %6, align 1, !dbg !52
  %tobool = icmp ne i8 %7, 0, !dbg !52
  br i1 %tobool, label %if.end, label %if.then, !dbg !50

if.then:                                          ; preds = %lor.lhs.false, %cond.end
  store i32 -1, ptr %retval, align 4, !dbg !53
  br label %return, !dbg !53

if.end:                                           ; preds = %lor.lhs.false
  store i32 0, ptr %i, align 4, !dbg !54
  br label %for.cond, !dbg !56

for.cond:                                         ; preds = %for.inc, %if.end
  %8 = load i32, ptr %i, align 4, !dbg !57
  %conv = sext i32 %8 to i64, !dbg !57
  %9 = load ptr, ptr %end.addr, align 8, !dbg !59
  %10 = load ptr, ptr %base.addr, align 8, !dbg !60
  %sub.ptr.lhs.cast = ptrtoint ptr %9 to i64, !dbg !61
  %sub.ptr.rhs.cast = ptrtoint ptr %10 to i64, !dbg !61
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !61
  %cmp2 = icmp slt i64 %conv, %sub.ptr.sub, !dbg !62
  br i1 %cmp2, label %for.body, label %for.end, !dbg !63

for.body:                                         ; preds = %for.cond
  %11 = load ptr, ptr %p, align 8, !dbg !64
  %12 = load i8, ptr %11, align 1, !dbg !67
  %conv4 = zext i8 %12 to i32, !dbg !67
  %and = and i32 %conv4, 192, !dbg !68
  %tobool5 = icmp ne i32 %and, 0, !dbg !68
  br i1 %tobool5, label %if.then6, label %if.else, !dbg !68

if.then6:                                         ; preds = %for.body
  %13 = load ptr, ptr %p, align 8, !dbg !69
  %add.ptr7 = getelementptr inbounds i8, ptr %13, i64 1, !dbg !72
  %14 = load ptr, ptr %end.addr, align 8, !dbg !73
  %cmp8 = icmp eq ptr %add.ptr7, %14, !dbg !74
  br i1 %cmp8, label %if.then10, label %if.end11, !dbg !74

if.then10:                                        ; preds = %if.then6
  store i32 -1, ptr %retval, align 4, !dbg !75
  br label %return, !dbg !75

if.end11:                                         ; preds = %if.then6
  %15 = load ptr, ptr %p, align 8, !dbg !76
  %arrayidx = getelementptr inbounds i8, ptr %15, i64 0, !dbg !76
  %16 = load i8, ptr %arrayidx, align 1, !dbg !76
  %conv12 = zext i8 %16 to i32, !dbg !76
  %and13 = and i32 %conv12, 63, !dbg !77
  %shl = shl i32 %and13, 8, !dbg !78
  %17 = load ptr, ptr %p, align 8, !dbg !79
  %arrayidx14 = getelementptr inbounds i8, ptr %17, i64 1, !dbg !79
  %18 = load i8, ptr %arrayidx14, align 1, !dbg !79
  %conv15 = zext i8 %18 to i32, !dbg !79
  %or = or i32 %shl, %conv15, !dbg !80
  store i32 %or, ptr %j, align 4, !dbg !81
  %19 = load i32, ptr %len, align 4, !dbg !82
  %cmp16 = icmp slt i32 %19, 0, !dbg !84
  br i1 %cmp16, label %if.then18, label %if.end24, !dbg !84

if.then18:                                        ; preds = %if.end11
  %20 = load ptr, ptr %p, align 8, !dbg !85
  %add.ptr19 = getelementptr inbounds i8, ptr %20, i64 2, !dbg !86
  %21 = load ptr, ptr %src.addr, align 8, !dbg !87
  %sub.ptr.lhs.cast20 = ptrtoint ptr %add.ptr19 to i64, !dbg !88
  %sub.ptr.rhs.cast21 = ptrtoint ptr %21 to i64, !dbg !88
  %sub.ptr.sub22 = sub i64 %sub.ptr.lhs.cast20, %sub.ptr.rhs.cast21, !dbg !88
  %conv23 = trunc i64 %sub.ptr.sub22 to i32, !dbg !85
  store i32 %conv23, ptr %len, align 4, !dbg !89
  br label %if.end24, !dbg !90

if.end24:                                         ; preds = %if.then18, %if.end11
  %22 = load i32, ptr %j, align 4, !dbg !91
  %conv25 = sext i32 %22 to i64, !dbg !91
  %23 = load ptr, ptr %end.addr, align 8, !dbg !93
  %24 = load ptr, ptr %base.addr, align 8, !dbg !94
  %sub.ptr.lhs.cast26 = ptrtoint ptr %23 to i64, !dbg !95
  %sub.ptr.rhs.cast27 = ptrtoint ptr %24 to i64, !dbg !95
  %sub.ptr.sub28 = sub i64 %sub.ptr.lhs.cast26, %sub.ptr.rhs.cast27, !dbg !95
  %cmp29 = icmp sge i64 %conv25, %sub.ptr.sub28, !dbg !96
  br i1 %cmp29, label %if.then31, label %if.end32, !dbg !96

if.then31:                                        ; preds = %if.end24
  store i32 -1, ptr %retval, align 4, !dbg !97
  br label %return, !dbg !97

if.end32:                                         ; preds = %if.end24
  %25 = load ptr, ptr %base.addr, align 8, !dbg !98
  %26 = load i32, ptr %j, align 4, !dbg !99
  %idx.ext33 = sext i32 %26 to i64, !dbg !100
  %add.ptr34 = getelementptr inbounds i8, ptr %25, i64 %idx.ext33, !dbg !100
  store ptr %add.ptr34, ptr %p, align 8, !dbg !101
  br label %if.end72, !dbg !102

if.else:                                          ; preds = %for.body
  %27 = load ptr, ptr %p, align 8, !dbg !103
  %28 = load i8, ptr %27, align 1, !dbg !105
  %tobool35 = icmp ne i8 %28, 0, !dbg !105
  br i1 %tobool35, label %if.then36, label %if.else61, !dbg !105

if.then36:                                        ; preds = %if.else
  %29 = load ptr, ptr %p, align 8, !dbg !106
  %30 = load i8, ptr %29, align 1, !dbg !108
  %conv37 = zext i8 %30 to i32, !dbg !108
  %add = add nsw i32 %conv37, 1, !dbg !109
  store i32 %add, ptr %j, align 4, !dbg !110
  %31 = load i32, ptr %j, align 4, !dbg !111
  %conv38 = sext i32 %31 to i64, !dbg !111
  %32 = load ptr, ptr %end.addr, align 8, !dbg !113
  %33 = load ptr, ptr %p, align 8, !dbg !114
  %sub.ptr.lhs.cast39 = ptrtoint ptr %32 to i64, !dbg !115
  %sub.ptr.rhs.cast40 = ptrtoint ptr %33 to i64, !dbg !115
  %sub.ptr.sub41 = sub i64 %sub.ptr.lhs.cast39, %sub.ptr.rhs.cast40, !dbg !115
  %cmp42 = icmp sge i64 %conv38, %sub.ptr.sub41, !dbg !116
  br i1 %cmp42, label %if.then51, label %lor.lhs.false44, !dbg !117

lor.lhs.false44:                                  ; preds = %if.then36
  %34 = load i32, ptr %j, align 4, !dbg !118
  %conv45 = sext i32 %34 to i64, !dbg !118
  %35 = load ptr, ptr %dend, align 8, !dbg !119
  %36 = load ptr, ptr %dest.addr, align 8, !dbg !120
  %sub.ptr.lhs.cast46 = ptrtoint ptr %35 to i64, !dbg !121
  %sub.ptr.rhs.cast47 = ptrtoint ptr %36 to i64, !dbg !121
  %sub.ptr.sub48 = sub i64 %sub.ptr.lhs.cast46, %sub.ptr.rhs.cast47, !dbg !121
  %cmp49 = icmp sgt i64 %conv45, %sub.ptr.sub48, !dbg !122
  br i1 %cmp49, label %if.then51, label %if.end52, !dbg !117

if.then51:                                        ; preds = %lor.lhs.false44, %if.then36
  store i32 -1, ptr %retval, align 4, !dbg !123
  br label %return, !dbg !123

if.end52:                                         ; preds = %lor.lhs.false44
  br label %while.cond, !dbg !124

while.cond:                                       ; preds = %while.body, %if.end52
  %37 = load i32, ptr %j, align 4, !dbg !125
  %dec = add nsw i32 %37, -1, !dbg !125
  store i32 %dec, ptr %j, align 4, !dbg !125
  %tobool53 = icmp ne i32 %dec, 0, !dbg !124
  br i1 %tobool53, label %while.body, label %while.end, !dbg !124

while.body:                                       ; preds = %while.cond
  %38 = load ptr, ptr %p, align 8, !dbg !126
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %38, i32 1, !dbg !126
  store ptr %incdec.ptr, ptr %p, align 8, !dbg !126
  %39 = load i8, ptr %incdec.ptr, align 1, !dbg !127
  %40 = load ptr, ptr %dest.addr, align 8, !dbg !128
  %incdec.ptr54 = getelementptr inbounds nuw i8, ptr %40, i32 1, !dbg !128
  store ptr %incdec.ptr54, ptr %dest.addr, align 8, !dbg !128
  store i8 %39, ptr %40, align 1, !dbg !129
  br label %while.cond, !dbg !124, !llvm.loop !130

while.end:                                        ; preds = %while.cond
  %41 = load ptr, ptr %p, align 8, !dbg !133
  %incdec.ptr55 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !133
  store ptr %incdec.ptr55, ptr %p, align 8, !dbg !133
  %42 = load i8, ptr %incdec.ptr55, align 1, !dbg !134
  %conv56 = zext i8 %42 to i32, !dbg !134
  %tobool57 = icmp ne i32 %conv56, 0, !dbg !134
  %43 = zext i1 %tobool57 to i64, !dbg !134
  %cond58 = select i1 %tobool57, i32 46, i32 0, !dbg !134
  %conv59 = trunc i32 %cond58 to i8, !dbg !134
  %44 = load ptr, ptr %dest.addr, align 8, !dbg !135
  %incdec.ptr60 = getelementptr inbounds nuw i8, ptr %44, i32 1, !dbg !135
  store ptr %incdec.ptr60, ptr %dest.addr, align 8, !dbg !135
  store i8 %conv59, ptr %44, align 1, !dbg !136
  br label %if.end71, !dbg !137

if.else61:                                        ; preds = %if.else
  %45 = load i32, ptr %len, align 4, !dbg !138
  %cmp62 = icmp slt i32 %45, 0, !dbg !141
  br i1 %cmp62, label %if.then64, label %if.end70, !dbg !141

if.then64:                                        ; preds = %if.else61
  %46 = load ptr, ptr %p, align 8, !dbg !142
  %add.ptr65 = getelementptr inbounds i8, ptr %46, i64 1, !dbg !143
  %47 = load ptr, ptr %src.addr, align 8, !dbg !144
  %sub.ptr.lhs.cast66 = ptrtoint ptr %add.ptr65 to i64, !dbg !145
  %sub.ptr.rhs.cast67 = ptrtoint ptr %47 to i64, !dbg !145
  %sub.ptr.sub68 = sub i64 %sub.ptr.lhs.cast66, %sub.ptr.rhs.cast67, !dbg !145
  %conv69 = trunc i64 %sub.ptr.sub68 to i32, !dbg !142
  store i32 %conv69, ptr %len, align 4, !dbg !146
  br label %if.end70, !dbg !147

if.end70:                                         ; preds = %if.then64, %if.else61
  %48 = load i32, ptr %len, align 4, !dbg !148
  store i32 %48, ptr %retval, align 4, !dbg !149
  br label %return, !dbg !149

if.end71:                                         ; preds = %while.end
  br label %if.end72

if.end72:                                         ; preds = %if.end71, %if.end32
  br label %for.inc, !dbg !150

for.inc:                                          ; preds = %if.end72
  %49 = load i32, ptr %i, align 4, !dbg !151
  %add73 = add nsw i32 %49, 2, !dbg !151
  store i32 %add73, ptr %i, align 4, !dbg !151
  br label %for.cond, !dbg !152, !llvm.loop !153

for.end:                                          ; preds = %for.cond
  store i32 -1, ptr %retval, align 4, !dbg !155
  br label %return, !dbg !155

return:                                           ; preds = %for.end, %if.end70, %if.then51, %if.then31, %if.then10, %if.then
  %50 = load i32, ptr %retval, align 4, !dbg !156
  ret i32 %50, !dbg !156
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!9}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "dn_expand_fixed.c", directory: ".", checksumkind: CSK_MD5, checksum: "3e7fd9bc9bfc10afcf133d238db77c69")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "__dn_expand", scope: !8, file: !8, line: 3, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !19)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !14, !14, !17, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !16)
!16 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!17 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !18, size: 64)
!18 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!19 = !{}
!20 = !DILocalVariable(name: "base", arg: 1, scope: !10, file: !8, line: 3, type: !14)
!21 = !DILocation(line: 3, column: 38, scope: !10)
!22 = !DILocalVariable(name: "end", arg: 2, scope: !10, file: !8, line: 3, type: !14)
!23 = !DILocation(line: 3, column: 65, scope: !10)
!24 = !DILocalVariable(name: "src", arg: 3, scope: !10, file: !8, line: 3, type: !14)
!25 = !DILocation(line: 3, column: 91, scope: !10)
!26 = !DILocalVariable(name: "dest", arg: 4, scope: !10, file: !8, line: 3, type: !17)
!27 = !DILocation(line: 3, column: 102, scope: !10)
!28 = !DILocalVariable(name: "space", arg: 5, scope: !10, file: !8, line: 3, type: !13)
!29 = !DILocation(line: 3, column: 112, scope: !10)
!30 = !DILocalVariable(name: "p", scope: !10, file: !8, line: 5, type: !14)
!31 = !DILocation(line: 5, column: 23, scope: !10)
!32 = !DILocation(line: 5, column: 27, scope: !10)
!33 = !DILocalVariable(name: "dend", scope: !10, file: !8, line: 6, type: !17)
!34 = !DILocation(line: 6, column: 8, scope: !10)
!35 = !DILocation(line: 6, column: 15, scope: !10)
!36 = !DILocation(line: 6, column: 23, scope: !10)
!37 = !DILocation(line: 6, column: 29, scope: !10)
!38 = !DILocation(line: 6, column: 43, scope: !10)
!39 = !DILocation(line: 6, column: 20, scope: !10)
!40 = !DILocalVariable(name: "len", scope: !10, file: !8, line: 7, type: !13)
!41 = !DILocation(line: 7, column: 6, scope: !10)
!42 = !DILocalVariable(name: "i", scope: !10, file: !8, line: 7, type: !13)
!43 = !DILocation(line: 7, column: 16, scope: !10)
!44 = !DILocalVariable(name: "j", scope: !10, file: !8, line: 7, type: !13)
!45 = !DILocation(line: 7, column: 19, scope: !10)
!46 = !DILocation(line: 8, column: 6, scope: !47)
!47 = distinct !DILexicalBlock(scope: !10, file: !8, line: 8, column: 6)
!48 = !DILocation(line: 8, column: 9, scope: !47)
!49 = !DILocation(line: 8, column: 7, scope: !47)
!50 = !DILocation(line: 8, column: 13, scope: !47)
!51 = !DILocation(line: 8, column: 18, scope: !47)
!52 = !DILocation(line: 8, column: 17, scope: !47)
!53 = !DILocation(line: 8, column: 21, scope: !47)
!54 = !DILocation(line: 10, column: 8, scope: !55)
!55 = distinct !DILexicalBlock(scope: !10, file: !8, line: 10, column: 2)
!56 = !DILocation(line: 10, column: 7, scope: !55)
!57 = !DILocation(line: 10, column: 12, scope: !58)
!58 = distinct !DILexicalBlock(scope: !55, file: !8, line: 10, column: 2)
!59 = !DILocation(line: 10, column: 16, scope: !58)
!60 = !DILocation(line: 10, column: 20, scope: !58)
!61 = !DILocation(line: 10, column: 19, scope: !58)
!62 = !DILocation(line: 10, column: 14, scope: !58)
!63 = !DILocation(line: 10, column: 2, scope: !55)
!64 = !DILocation(line: 11, column: 8, scope: !65)
!65 = distinct !DILexicalBlock(scope: !66, file: !8, line: 11, column: 7)
!66 = distinct !DILexicalBlock(scope: !58, file: !8, line: 10, column: 32)
!67 = !DILocation(line: 11, column: 7, scope: !65)
!68 = !DILocation(line: 11, column: 10, scope: !65)
!69 = !DILocation(line: 12, column: 8, scope: !70)
!70 = distinct !DILexicalBlock(scope: !71, file: !8, line: 12, column: 8)
!71 = distinct !DILexicalBlock(scope: !65, file: !8, line: 11, column: 18)
!72 = !DILocation(line: 12, column: 9, scope: !70)
!73 = !DILocation(line: 12, column: 13, scope: !70)
!74 = !DILocation(line: 12, column: 11, scope: !70)
!75 = !DILocation(line: 12, column: 18, scope: !70)
!76 = !DILocation(line: 13, column: 10, scope: !71)
!77 = !DILocation(line: 13, column: 15, scope: !71)
!78 = !DILocation(line: 13, column: 23, scope: !71)
!79 = !DILocation(line: 13, column: 31, scope: !71)
!80 = !DILocation(line: 13, column: 29, scope: !71)
!81 = !DILocation(line: 13, column: 6, scope: !71)
!82 = !DILocation(line: 14, column: 8, scope: !83)
!83 = distinct !DILexicalBlock(scope: !71, file: !8, line: 14, column: 8)
!84 = !DILocation(line: 14, column: 12, scope: !83)
!85 = !DILocation(line: 14, column: 23, scope: !83)
!86 = !DILocation(line: 14, column: 24, scope: !83)
!87 = !DILocation(line: 14, column: 27, scope: !83)
!88 = !DILocation(line: 14, column: 26, scope: !83)
!89 = !DILocation(line: 14, column: 21, scope: !83)
!90 = !DILocation(line: 14, column: 17, scope: !83)
!91 = !DILocation(line: 15, column: 8, scope: !92)
!92 = distinct !DILexicalBlock(scope: !71, file: !8, line: 15, column: 8)
!93 = !DILocation(line: 15, column: 13, scope: !92)
!94 = !DILocation(line: 15, column: 17, scope: !92)
!95 = !DILocation(line: 15, column: 16, scope: !92)
!96 = !DILocation(line: 15, column: 10, scope: !92)
!97 = !DILocation(line: 15, column: 23, scope: !92)
!98 = !DILocation(line: 16, column: 8, scope: !71)
!99 = !DILocation(line: 16, column: 13, scope: !71)
!100 = !DILocation(line: 16, column: 12, scope: !71)
!101 = !DILocation(line: 16, column: 6, scope: !71)
!102 = !DILocation(line: 17, column: 3, scope: !71)
!103 = !DILocation(line: 17, column: 15, scope: !104)
!104 = distinct !DILexicalBlock(scope: !65, file: !8, line: 17, column: 14)
!105 = !DILocation(line: 17, column: 14, scope: !104)
!106 = !DILocation(line: 18, column: 9, scope: !107)
!107 = distinct !DILexicalBlock(scope: !104, file: !8, line: 17, column: 18)
!108 = !DILocation(line: 18, column: 8, scope: !107)
!109 = !DILocation(line: 18, column: 10, scope: !107)
!110 = !DILocation(line: 18, column: 6, scope: !107)
!111 = !DILocation(line: 19, column: 8, scope: !112)
!112 = distinct !DILexicalBlock(scope: !107, file: !8, line: 19, column: 8)
!113 = !DILocation(line: 19, column: 11, scope: !112)
!114 = !DILocation(line: 19, column: 15, scope: !112)
!115 = !DILocation(line: 19, column: 14, scope: !112)
!116 = !DILocation(line: 19, column: 9, scope: !112)
!117 = !DILocation(line: 19, column: 17, scope: !112)
!118 = !DILocation(line: 19, column: 20, scope: !112)
!119 = !DILocation(line: 19, column: 22, scope: !112)
!120 = !DILocation(line: 19, column: 27, scope: !112)
!121 = !DILocation(line: 19, column: 26, scope: !112)
!122 = !DILocation(line: 19, column: 21, scope: !112)
!123 = !DILocation(line: 19, column: 33, scope: !112)
!124 = !DILocation(line: 20, column: 4, scope: !107)
!125 = !DILocation(line: 20, column: 11, scope: !107)
!126 = !DILocation(line: 20, column: 27, scope: !107)
!127 = !DILocation(line: 20, column: 26, scope: !107)
!128 = !DILocation(line: 20, column: 21, scope: !107)
!129 = !DILocation(line: 20, column: 24, scope: !107)
!130 = distinct !{!130, !124, !131, !132}
!131 = !DILocation(line: 20, column: 29, scope: !107)
!132 = !{!"llvm.loop.mustprogress"}
!133 = !DILocation(line: 21, column: 15, scope: !107)
!134 = !DILocation(line: 21, column: 14, scope: !107)
!135 = !DILocation(line: 21, column: 9, scope: !107)
!136 = !DILocation(line: 21, column: 12, scope: !107)
!137 = !DILocation(line: 22, column: 3, scope: !107)
!138 = !DILocation(line: 23, column: 8, scope: !139)
!139 = distinct !DILexicalBlock(scope: !140, file: !8, line: 23, column: 8)
!140 = distinct !DILexicalBlock(scope: !104, file: !8, line: 22, column: 10)
!141 = !DILocation(line: 23, column: 12, scope: !139)
!142 = !DILocation(line: 23, column: 23, scope: !139)
!143 = !DILocation(line: 23, column: 24, scope: !139)
!144 = !DILocation(line: 23, column: 27, scope: !139)
!145 = !DILocation(line: 23, column: 26, scope: !139)
!146 = !DILocation(line: 23, column: 21, scope: !139)
!147 = !DILocation(line: 23, column: 17, scope: !139)
!148 = !DILocation(line: 24, column: 11, scope: !140)
!149 = !DILocation(line: 24, column: 4, scope: !140)
!150 = !DILocation(line: 26, column: 2, scope: !66)
!151 = !DILocation(line: 10, column: 27, scope: !58)
!152 = !DILocation(line: 10, column: 2, scope: !58)
!153 = distinct !{!153, !63, !154, !132}
!154 = !DILocation(line: 26, column: 2, scope: !55)
!155 = !DILocation(line: 27, column: 2, scope: !10)
!156 = !DILocation(line: 28, column: 1, scope: !10)
