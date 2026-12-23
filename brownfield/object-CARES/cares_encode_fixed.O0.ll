; ModuleID = 'cares_encode_fixed.c'
source_filename = "cares_encode_fixed.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @cares_encode_fixed(ptr noundef %q0, ptr noundef %name) #0 !dbg !13 {
entry:
  %retval = alloca i32, align 4
  %q0.addr = alloca ptr, align 8
  %name.addr = alloca ptr, align 8
  %len = alloca i64, align 8
  %q = alloca ptr, align 8
  %p = alloca ptr, align 8
  store ptr %q0, ptr %q0.addr, align 8
    #dbg_declare(ptr %q0.addr, !21, !DIExpression(), !22)
  store ptr %name, ptr %name.addr, align 8
    #dbg_declare(ptr %name.addr, !23, !DIExpression(), !24)
    #dbg_declare(ptr %len, !25, !DIExpression(), !29)
    #dbg_declare(ptr %q, !30, !DIExpression(), !31)
  %0 = load ptr, ptr %q0.addr, align 8, !dbg !32
  store ptr %0, ptr %q, align 8, !dbg !31
    #dbg_declare(ptr %p, !33, !DIExpression(), !34)
  %1 = load ptr, ptr %name.addr, align 8, !dbg !35
  %arrayidx = getelementptr inbounds i8, ptr %1, i64 0, !dbg !35
  %2 = load i8, ptr %arrayidx, align 1, !dbg !35
  %conv = sext i8 %2 to i32, !dbg !35
  %cmp = icmp eq i32 %conv, 46, !dbg !37
  br i1 %cmp, label %land.lhs.true, label %if.end, !dbg !38

land.lhs.true:                                    ; preds = %entry
  %3 = load ptr, ptr %name.addr, align 8, !dbg !39
  %arrayidx2 = getelementptr inbounds i8, ptr %3, i64 1, !dbg !39
  %4 = load i8, ptr %arrayidx2, align 1, !dbg !39
  %conv3 = sext i8 %4 to i32, !dbg !39
  %cmp4 = icmp eq i32 %conv3, 0, !dbg !40
  br i1 %cmp4, label %if.then, label %if.end, !dbg !38

if.then:                                          ; preds = %land.lhs.true
  %5 = load ptr, ptr %name.addr, align 8, !dbg !41
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %5, i32 1, !dbg !41
  store ptr %incdec.ptr, ptr %name.addr, align 8, !dbg !41
  br label %if.end, !dbg !42

if.end:                                           ; preds = %if.then, %land.lhs.true, %entry
  br label %while.cond, !dbg !43

while.cond:                                       ; preds = %if.end59, %if.end
  %6 = load ptr, ptr %name.addr, align 8, !dbg !44
  %7 = load i8, ptr %6, align 1, !dbg !45
  %tobool = icmp ne i8 %7, 0, !dbg !43
  br i1 %tobool, label %while.body, label %while.end.loopexit, !dbg !43

while.body:                                       ; preds = %while.cond
  %8 = load ptr, ptr %name.addr, align 8, !dbg !46
  %9 = load i8, ptr %8, align 1, !dbg !49
  %conv6 = sext i8 %9 to i32, !dbg !49
  %cmp7 = icmp eq i32 %conv6, 46, !dbg !50
  br i1 %cmp7, label %if.then9, label %if.end10, !dbg !50

if.then9:                                         ; preds = %while.body
  store i32 -1, ptr %retval, align 4, !dbg !51
  br label %return, !dbg !51

if.end10:                                         ; preds = %while.body
  store i64 0, ptr %len, align 8, !dbg !53
  %10 = load ptr, ptr %name.addr, align 8, !dbg !54
  store ptr %10, ptr %p, align 8, !dbg !56
  br label %for.cond, !dbg !57

for.cond:                                         ; preds = %for.inc, %if.end10
  %11 = load ptr, ptr %p, align 8, !dbg !58
  %12 = load i8, ptr %11, align 1, !dbg !60
  %conv11 = sext i8 %12 to i32, !dbg !60
  %tobool12 = icmp ne i32 %conv11, 0, !dbg !60
  br i1 %tobool12, label %land.rhs, label %land.end, !dbg !61

land.rhs:                                         ; preds = %for.cond
  %13 = load ptr, ptr %p, align 8, !dbg !62
  %14 = load i8, ptr %13, align 1, !dbg !63
  %conv13 = sext i8 %14 to i32, !dbg !63
  %cmp14 = icmp ne i32 %conv13, 46, !dbg !64
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond
  %15 = phi i1 [ false, %for.cond ], [ %cmp14, %land.rhs ], !dbg !65
  br i1 %15, label %for.body, label %for.end, !dbg !66

for.body:                                         ; preds = %land.end
  %16 = load ptr, ptr %p, align 8, !dbg !67
  %17 = load i8, ptr %16, align 1, !dbg !70
  %conv16 = sext i8 %17 to i32, !dbg !70
  %cmp17 = icmp eq i32 %conv16, 92, !dbg !71
  br i1 %cmp17, label %land.lhs.true19, label %if.end25, !dbg !72

land.lhs.true19:                                  ; preds = %for.body
  %18 = load ptr, ptr %p, align 8, !dbg !73
  %add.ptr = getelementptr inbounds i8, ptr %18, i64 1, !dbg !74
  %19 = load i8, ptr %add.ptr, align 1, !dbg !75
  %conv20 = sext i8 %19 to i32, !dbg !75
  %cmp21 = icmp ne i32 %conv20, 0, !dbg !76
  br i1 %cmp21, label %if.then23, label %if.end25, !dbg !72

if.then23:                                        ; preds = %land.lhs.true19
  %20 = load ptr, ptr %p, align 8, !dbg !77
  %incdec.ptr24 = getelementptr inbounds nuw i8, ptr %20, i32 1, !dbg !77
  store ptr %incdec.ptr24, ptr %p, align 8, !dbg !77
  br label %if.end25, !dbg !78

if.end25:                                         ; preds = %if.then23, %land.lhs.true19, %for.body
  %21 = load i64, ptr %len, align 8, !dbg !79
  %inc = add i64 %21, 1, !dbg !79
  store i64 %inc, ptr %len, align 8, !dbg !79
  br label %for.inc, !dbg !80

for.inc:                                          ; preds = %if.end25
  %22 = load ptr, ptr %p, align 8, !dbg !81
  %incdec.ptr26 = getelementptr inbounds nuw i8, ptr %22, i32 1, !dbg !81
  store ptr %incdec.ptr26, ptr %p, align 8, !dbg !81
  br label %for.cond, !dbg !82, !llvm.loop !83

for.end:                                          ; preds = %land.end
  %23 = load i64, ptr %len, align 8, !dbg !86
  %cmp27 = icmp ugt i64 %23, 63, !dbg !88
  br i1 %cmp27, label %if.then29, label %if.end30, !dbg !88

if.then29:                                        ; preds = %for.end
  store i32 -1, ptr %retval, align 4, !dbg !89
  br label %return, !dbg !89

if.end30:                                         ; preds = %for.end
  %24 = load i64, ptr %len, align 8, !dbg !91
  %conv31 = trunc i64 %24 to i8, !dbg !92
  %25 = load ptr, ptr %q, align 8, !dbg !93
  %incdec.ptr32 = getelementptr inbounds nuw i8, ptr %25, i32 1, !dbg !93
  store ptr %incdec.ptr32, ptr %q, align 8, !dbg !93
  store i8 %conv31, ptr %25, align 1, !dbg !94
  %26 = load ptr, ptr %name.addr, align 8, !dbg !95
  store ptr %26, ptr %p, align 8, !dbg !97
  br label %for.cond33, !dbg !98

for.cond33:                                       ; preds = %for.inc54, %if.end30
  %27 = load ptr, ptr %p, align 8, !dbg !99
  %28 = load i8, ptr %27, align 1, !dbg !101
  %conv34 = sext i8 %28 to i32, !dbg !101
  %tobool35 = icmp ne i32 %conv34, 0, !dbg !101
  br i1 %tobool35, label %land.rhs36, label %land.end40, !dbg !102

land.rhs36:                                       ; preds = %for.cond33
  %29 = load ptr, ptr %p, align 8, !dbg !103
  %30 = load i8, ptr %29, align 1, !dbg !104
  %conv37 = sext i8 %30 to i32, !dbg !104
  %cmp38 = icmp ne i32 %conv37, 46, !dbg !105
  br label %land.end40

land.end40:                                       ; preds = %land.rhs36, %for.cond33
  %31 = phi i1 [ false, %for.cond33 ], [ %cmp38, %land.rhs36 ], !dbg !106
  br i1 %31, label %for.body41, label %for.end56, !dbg !107

for.body41:                                       ; preds = %land.end40
  %32 = load ptr, ptr %p, align 8, !dbg !108
  %33 = load i8, ptr %32, align 1, !dbg !111
  %conv42 = sext i8 %33 to i32, !dbg !111
  %cmp43 = icmp eq i32 %conv42, 92, !dbg !112
  br i1 %cmp43, label %land.lhs.true45, label %if.end52, !dbg !113

land.lhs.true45:                                  ; preds = %for.body41
  %34 = load ptr, ptr %p, align 8, !dbg !114
  %add.ptr46 = getelementptr inbounds i8, ptr %34, i64 1, !dbg !115
  %35 = load i8, ptr %add.ptr46, align 1, !dbg !116
  %conv47 = sext i8 %35 to i32, !dbg !116
  %cmp48 = icmp ne i32 %conv47, 0, !dbg !117
  br i1 %cmp48, label %if.then50, label %if.end52, !dbg !113

if.then50:                                        ; preds = %land.lhs.true45
  %36 = load ptr, ptr %p, align 8, !dbg !118
  %incdec.ptr51 = getelementptr inbounds nuw i8, ptr %36, i32 1, !dbg !118
  store ptr %incdec.ptr51, ptr %p, align 8, !dbg !118
  br label %if.end52, !dbg !119

if.end52:                                         ; preds = %if.then50, %land.lhs.true45, %for.body41
  %37 = load ptr, ptr %p, align 8, !dbg !120
  %38 = load i8, ptr %37, align 1, !dbg !121
  %39 = load ptr, ptr %q, align 8, !dbg !122
  %incdec.ptr53 = getelementptr inbounds nuw i8, ptr %39, i32 1, !dbg !122
  store ptr %incdec.ptr53, ptr %q, align 8, !dbg !122
  store i8 %38, ptr %39, align 1, !dbg !123
  br label %for.inc54, !dbg !124

for.inc54:                                        ; preds = %if.end52
  %40 = load ptr, ptr %p, align 8, !dbg !125
  %incdec.ptr55 = getelementptr inbounds nuw i8, ptr %40, i32 1, !dbg !125
  store ptr %incdec.ptr55, ptr %p, align 8, !dbg !125
  br label %for.cond33, !dbg !126, !llvm.loop !127

for.end56:                                        ; preds = %land.end40
  %41 = load ptr, ptr %p, align 8, !dbg !129
  %42 = load i8, ptr %41, align 1, !dbg !131
  %tobool57 = icmp ne i8 %42, 0, !dbg !131
  br i1 %tobool57, label %if.end59, label %if.then58, !dbg !132

if.then58:                                        ; preds = %for.end56
  br label %while.end, !dbg !133

if.end59:                                         ; preds = %for.end56
  %43 = load ptr, ptr %p, align 8, !dbg !134
  %add.ptr60 = getelementptr inbounds i8, ptr %43, i64 1, !dbg !135
  store ptr %add.ptr60, ptr %name.addr, align 8, !dbg !136
  br label %while.cond, !dbg !43, !llvm.loop !137

while.end.loopexit:                               ; preds = %while.cond
  br label %while.end, !dbg !139

while.end:                                        ; preds = %while.end.loopexit, %if.then58
  %44 = load ptr, ptr %q, align 8, !dbg !139
  %incdec.ptr61 = getelementptr inbounds nuw i8, ptr %44, i32 1, !dbg !139
  store ptr %incdec.ptr61, ptr %q, align 8, !dbg !139
  store i8 0, ptr %44, align 1, !dbg !140
  %45 = load ptr, ptr %q, align 8, !dbg !141
  %46 = load ptr, ptr %q0.addr, align 8, !dbg !142
  %sub.ptr.lhs.cast = ptrtoint ptr %45 to i64, !dbg !143
  %sub.ptr.rhs.cast = ptrtoint ptr %46 to i64, !dbg !143
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !143
  %conv62 = trunc i64 %sub.ptr.sub to i32, !dbg !144
  store i32 %conv62, ptr %retval, align 4, !dbg !145
  br label %return, !dbg !145

return:                                           ; preds = %while.end, %if.then29, %if.then9
  %47 = load i32, ptr %retval, align 4, !dbg !146
  ret i32 %47, !dbg !146
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!12}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "cares_encode_fixed.c", directory: ".", checksumkind: CSK_MD5, checksum: "ae13072bbfe12bc074e0867c9a0dcc87")
!9 = !{!10, !11}
!10 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!11 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!12 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!13 = distinct !DISubprogram(name: "cares_encode_fixed", scope: !8, file: !8, line: 23, type: !14, scopeLine: 24, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!14 = !DISubroutineType(types: !15)
!15 = !{!11, !16, !17}
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !10, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !18, size: 64)
!18 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !19)
!19 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!20 = !{}
!21 = !DILocalVariable(name: "q0", arg: 1, scope: !13, file: !8, line: 23, type: !16)
!22 = !DILocation(line: 23, column: 35, scope: !13)
!23 = !DILocalVariable(name: "name", arg: 2, scope: !13, file: !8, line: 23, type: !17)
!24 = !DILocation(line: 23, column: 51, scope: !13)
!25 = !DILocalVariable(name: "len", scope: !13, file: !8, line: 25, type: !26)
!26 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !27, line: 18, baseType: !28)
!27 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!28 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!29 = !DILocation(line: 25, column: 10, scope: !13)
!30 = !DILocalVariable(name: "q", scope: !13, file: !8, line: 26, type: !16)
!31 = !DILocation(line: 26, column: 18, scope: !13)
!32 = !DILocation(line: 26, column: 22, scope: !13)
!33 = !DILocalVariable(name: "p", scope: !13, file: !8, line: 27, type: !17)
!34 = !DILocation(line: 27, column: 15, scope: !13)
!35 = !DILocation(line: 29, column: 7, scope: !36)
!36 = distinct !DILexicalBlock(scope: !13, file: !8, line: 29, column: 7)
!37 = !DILocation(line: 29, column: 15, scope: !36)
!38 = !DILocation(line: 29, column: 22, scope: !36)
!39 = !DILocation(line: 29, column: 25, scope: !36)
!40 = !DILocation(line: 29, column: 33, scope: !36)
!41 = !DILocation(line: 30, column: 9, scope: !36)
!42 = !DILocation(line: 30, column: 5, scope: !36)
!43 = !DILocation(line: 33, column: 3, scope: !13)
!44 = !DILocation(line: 33, column: 11, scope: !13)
!45 = !DILocation(line: 33, column: 10, scope: !13)
!46 = !DILocation(line: 35, column: 12, scope: !47)
!47 = distinct !DILexicalBlock(scope: !48, file: !8, line: 35, column: 11)
!48 = distinct !DILexicalBlock(scope: !13, file: !8, line: 34, column: 5)
!49 = !DILocation(line: 35, column: 11, scope: !47)
!50 = !DILocation(line: 35, column: 17, scope: !47)
!51 = !DILocation(line: 36, column: 9, scope: !52)
!52 = distinct !DILexicalBlock(scope: !47, file: !8, line: 35, column: 25)
!53 = !DILocation(line: 40, column: 11, scope: !48)
!54 = !DILocation(line: 41, column: 16, scope: !55)
!55 = distinct !DILexicalBlock(scope: !48, file: !8, line: 41, column: 7)
!56 = !DILocation(line: 41, column: 14, scope: !55)
!57 = !DILocation(line: 41, column: 12, scope: !55)
!58 = !DILocation(line: 41, column: 23, scope: !59)
!59 = distinct !DILexicalBlock(scope: !55, file: !8, line: 41, column: 7)
!60 = !DILocation(line: 41, column: 22, scope: !59)
!61 = !DILocation(line: 41, column: 25, scope: !59)
!62 = !DILocation(line: 41, column: 29, scope: !59)
!63 = !DILocation(line: 41, column: 28, scope: !59)
!64 = !DILocation(line: 41, column: 31, scope: !59)
!65 = !DILocation(line: 0, scope: !59)
!66 = !DILocation(line: 41, column: 7, scope: !55)
!67 = !DILocation(line: 43, column: 16, scope: !68)
!68 = distinct !DILexicalBlock(scope: !69, file: !8, line: 43, column: 15)
!69 = distinct !DILexicalBlock(scope: !59, file: !8, line: 42, column: 9)
!70 = !DILocation(line: 43, column: 15, scope: !68)
!71 = !DILocation(line: 43, column: 18, scope: !68)
!72 = !DILocation(line: 43, column: 26, scope: !68)
!73 = !DILocation(line: 43, column: 31, scope: !68)
!74 = !DILocation(line: 43, column: 33, scope: !68)
!75 = !DILocation(line: 43, column: 29, scope: !68)
!76 = !DILocation(line: 43, column: 38, scope: !68)
!77 = !DILocation(line: 44, column: 14, scope: !68)
!78 = !DILocation(line: 44, column: 13, scope: !68)
!79 = !DILocation(line: 45, column: 14, scope: !69)
!80 = !DILocation(line: 46, column: 9, scope: !69)
!81 = !DILocation(line: 41, column: 40, scope: !59)
!82 = !DILocation(line: 41, column: 7, scope: !59)
!83 = distinct !{!83, !66, !84, !85}
!84 = !DILocation(line: 46, column: 9, scope: !55)
!85 = !{!"llvm.loop.mustprogress"}
!86 = !DILocation(line: 47, column: 11, scope: !87)
!87 = distinct !DILexicalBlock(scope: !48, file: !8, line: 47, column: 11)
!88 = !DILocation(line: 47, column: 15, scope: !87)
!89 = !DILocation(line: 48, column: 9, scope: !90)
!90 = distinct !DILexicalBlock(scope: !87, file: !8, line: 47, column: 45)
!91 = !DILocation(line: 52, column: 29, scope: !48)
!92 = !DILocation(line: 52, column: 14, scope: !48)
!93 = !DILocation(line: 52, column: 9, scope: !48)
!94 = !DILocation(line: 52, column: 12, scope: !48)
!95 = !DILocation(line: 53, column: 16, scope: !96)
!96 = distinct !DILexicalBlock(scope: !48, file: !8, line: 53, column: 7)
!97 = !DILocation(line: 53, column: 14, scope: !96)
!98 = !DILocation(line: 53, column: 12, scope: !96)
!99 = !DILocation(line: 53, column: 23, scope: !100)
!100 = distinct !DILexicalBlock(scope: !96, file: !8, line: 53, column: 7)
!101 = !DILocation(line: 53, column: 22, scope: !100)
!102 = !DILocation(line: 53, column: 25, scope: !100)
!103 = !DILocation(line: 53, column: 29, scope: !100)
!104 = !DILocation(line: 53, column: 28, scope: !100)
!105 = !DILocation(line: 53, column: 31, scope: !100)
!106 = !DILocation(line: 0, scope: !100)
!107 = !DILocation(line: 53, column: 7, scope: !96)
!108 = !DILocation(line: 55, column: 16, scope: !109)
!109 = distinct !DILexicalBlock(scope: !110, file: !8, line: 55, column: 15)
!110 = distinct !DILexicalBlock(scope: !100, file: !8, line: 54, column: 9)
!111 = !DILocation(line: 55, column: 15, scope: !109)
!112 = !DILocation(line: 55, column: 18, scope: !109)
!113 = !DILocation(line: 55, column: 26, scope: !109)
!114 = !DILocation(line: 55, column: 31, scope: !109)
!115 = !DILocation(line: 55, column: 33, scope: !109)
!116 = !DILocation(line: 55, column: 29, scope: !109)
!117 = !DILocation(line: 55, column: 38, scope: !109)
!118 = !DILocation(line: 56, column: 14, scope: !109)
!119 = !DILocation(line: 56, column: 13, scope: !109)
!120 = !DILocation(line: 57, column: 19, scope: !110)
!121 = !DILocation(line: 57, column: 18, scope: !110)
!122 = !DILocation(line: 57, column: 13, scope: !110)
!123 = !DILocation(line: 57, column: 16, scope: !110)
!124 = !DILocation(line: 58, column: 9, scope: !110)
!125 = !DILocation(line: 53, column: 40, scope: !100)
!126 = !DILocation(line: 53, column: 7, scope: !100)
!127 = distinct !{!127, !107, !128, !85}
!128 = !DILocation(line: 58, column: 9, scope: !96)
!129 = !DILocation(line: 61, column: 13, scope: !130)
!130 = distinct !DILexicalBlock(scope: !48, file: !8, line: 61, column: 11)
!131 = !DILocation(line: 61, column: 12, scope: !130)
!132 = !DILocation(line: 61, column: 11, scope: !130)
!133 = !DILocation(line: 62, column: 9, scope: !130)
!134 = !DILocation(line: 63, column: 14, scope: !48)
!135 = !DILocation(line: 63, column: 16, scope: !48)
!136 = !DILocation(line: 63, column: 12, scope: !48)
!137 = distinct !{!137, !43, !138, !85}
!138 = !DILocation(line: 64, column: 5, scope: !13)
!139 = !DILocation(line: 67, column: 5, scope: !13)
!140 = !DILocation(line: 67, column: 8, scope: !13)
!141 = !DILocation(line: 69, column: 16, scope: !13)
!142 = !DILocation(line: 69, column: 20, scope: !13)
!143 = !DILocation(line: 69, column: 18, scope: !13)
!144 = !DILocation(line: 69, column: 10, scope: !13)
!145 = !DILocation(line: 69, column: 3, scope: !13)
!146 = !DILocation(line: 70, column: 1, scope: !13)
