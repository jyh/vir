; ModuleID = 'unescape_fixed.c'
source_filename = "unescape_fixed.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @unescape_args_fixed(ptr noundef %NewArgv) #0 !dbg !13 {
entry:
  %retval = alloca ptr, align 8
  %NewArgv.addr = alloca ptr, align 8
  %to = alloca ptr, align 8
  %from = alloca ptr, align 8
  %av = alloca ptr, align 8
  %size = alloca i64, align 8
  %user_args = alloca ptr, align 8
  store ptr %NewArgv, ptr %NewArgv.addr, align 8
    #dbg_declare(ptr %NewArgv.addr, !20, !DIExpression(), !21)
    #dbg_declare(ptr %to, !22, !DIExpression(), !23)
    #dbg_declare(ptr %from, !24, !DIExpression(), !25)
    #dbg_declare(ptr %av, !26, !DIExpression(), !27)
    #dbg_declare(ptr %size, !28, !DIExpression(), !34)
    #dbg_declare(ptr %user_args, !35, !DIExpression(), !36)
  store i64 0, ptr %size, align 8, !dbg !37
  %0 = load ptr, ptr %NewArgv.addr, align 8, !dbg !39
  %add.ptr = getelementptr inbounds ptr, ptr %0, i64 1, !dbg !40
  store ptr %add.ptr, ptr %av, align 8, !dbg !41
  br label %for.cond, !dbg !42

for.cond:                                         ; preds = %for.inc, %entry
  %1 = load ptr, ptr %av, align 8, !dbg !43
  %2 = load ptr, ptr %1, align 8, !dbg !45
  %tobool = icmp ne ptr %2, null, !dbg !46
  br i1 %tobool, label %for.body, label %for.end, !dbg !46

for.body:                                         ; preds = %for.cond
  %3 = load ptr, ptr %av, align 8, !dbg !47
  %4 = load ptr, ptr %3, align 8, !dbg !48
  %call = call i64 @strlen(ptr noundef %4) #4, !dbg !49
  %add = add i64 %call, 1, !dbg !50
  %5 = load i64, ptr %size, align 8, !dbg !51
  %add1 = add i64 %5, %add, !dbg !51
  store i64 %add1, ptr %size, align 8, !dbg !51
  br label %for.inc, !dbg !52

for.inc:                                          ; preds = %for.body
  %6 = load ptr, ptr %av, align 8, !dbg !53
  %incdec.ptr = getelementptr inbounds nuw ptr, ptr %6, i32 1, !dbg !53
  store ptr %incdec.ptr, ptr %av, align 8, !dbg !53
  br label %for.cond, !dbg !54, !llvm.loop !55

for.end:                                          ; preds = %for.cond
  %7 = load i64, ptr %size, align 8, !dbg !58
  %cmp = icmp eq i64 %7, 0, !dbg !60
  br i1 %cmp, label %if.then, label %lor.lhs.false, !dbg !61

lor.lhs.false:                                    ; preds = %for.end
  %8 = load i64, ptr %size, align 8, !dbg !62
  %call2 = call ptr @malloc(i64 noundef %8) #5, !dbg !63
  store ptr %call2, ptr %user_args, align 8, !dbg !64
  %cmp3 = icmp eq ptr %call2, null, !dbg !65
  br i1 %cmp3, label %if.then, label %if.end, !dbg !61

if.then:                                          ; preds = %lor.lhs.false, %for.end
  store ptr null, ptr %retval, align 8, !dbg !66
  br label %return, !dbg !66

if.end:                                           ; preds = %lor.lhs.false
  %9 = load ptr, ptr %user_args, align 8, !dbg !68
  store ptr %9, ptr %to, align 8, !dbg !70
  %10 = load ptr, ptr %NewArgv.addr, align 8, !dbg !71
  %add.ptr4 = getelementptr inbounds ptr, ptr %10, i64 1, !dbg !72
  store ptr %add.ptr4, ptr %av, align 8, !dbg !73
  br label %for.cond5, !dbg !74

for.cond5:                                        ; preds = %for.inc38, %if.end
  %11 = load ptr, ptr %av, align 8, !dbg !75
  %12 = load ptr, ptr %11, align 8, !dbg !77
  store ptr %12, ptr %from, align 8, !dbg !78
  %tobool6 = icmp ne ptr %12, null, !dbg !79
  br i1 %tobool6, label %for.body7, label %for.end40, !dbg !79

for.body7:                                        ; preds = %for.cond5
  br label %while.cond, !dbg !80

while.cond:                                       ; preds = %if.end26, %for.body7
  %13 = load ptr, ptr %from, align 8, !dbg !82
  %14 = load i8, ptr %13, align 1, !dbg !83
  %tobool8 = icmp ne i8 %14, 0, !dbg !80
  br i1 %tobool8, label %while.body, label %while.end, !dbg !80

while.body:                                       ; preds = %while.cond
  %15 = load ptr, ptr %from, align 8, !dbg !84
  %arrayidx = getelementptr inbounds i8, ptr %15, i64 0, !dbg !84
  %16 = load i8, ptr %arrayidx, align 1, !dbg !84
  %conv = sext i8 %16 to i32, !dbg !84
  %cmp9 = icmp eq i32 %conv, 92, !dbg !87
  br i1 %cmp9, label %land.lhs.true, label %if.end22, !dbg !88

land.lhs.true:                                    ; preds = %while.body
  %17 = load ptr, ptr %from, align 8, !dbg !89
  %arrayidx11 = getelementptr inbounds i8, ptr %17, i64 1, !dbg !89
  %18 = load i8, ptr %arrayidx11, align 1, !dbg !89
  %conv12 = sext i8 %18 to i32, !dbg !89
  %cmp13 = icmp ne i32 %conv12, 0, !dbg !90
  br i1 %cmp13, label %land.lhs.true15, label %if.end22, !dbg !91

land.lhs.true15:                                  ; preds = %land.lhs.true
  %19 = load ptr, ptr %from, align 8, !dbg !92
  %arrayidx16 = getelementptr inbounds i8, ptr %19, i64 1, !dbg !92
  %20 = load i8, ptr %arrayidx16, align 1, !dbg !92
  %conv17 = zext i8 %20 to i32, !dbg !93
  %call18 = call i32 @isspace(i32 noundef %conv17) #6, !dbg !94
  %tobool19 = icmp ne i32 %call18, 0, !dbg !94
  br i1 %tobool19, label %if.end22, label %if.then20, !dbg !91

if.then20:                                        ; preds = %land.lhs.true15
  %21 = load ptr, ptr %from, align 8, !dbg !95
  %incdec.ptr21 = getelementptr inbounds nuw i8, ptr %21, i32 1, !dbg !95
  store ptr %incdec.ptr21, ptr %from, align 8, !dbg !95
  br label %if.end22, !dbg !97

if.end22:                                         ; preds = %if.then20, %land.lhs.true15, %land.lhs.true, %while.body
  %22 = load i64, ptr %size, align 8, !dbg !98
  %23 = load ptr, ptr %to, align 8, !dbg !100
  %24 = load ptr, ptr %user_args, align 8, !dbg !101
  %sub.ptr.lhs.cast = ptrtoint ptr %23 to i64, !dbg !102
  %sub.ptr.rhs.cast = ptrtoint ptr %24 to i64, !dbg !102
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !102
  %sub = sub i64 %22, %sub.ptr.sub, !dbg !103
  %cmp23 = icmp ult i64 %sub, 1, !dbg !104
  br i1 %cmp23, label %if.then25, label %if.end26, !dbg !104

if.then25:                                        ; preds = %if.end22
  store ptr null, ptr %retval, align 8, !dbg !105
  br label %return, !dbg !105

if.end26:                                         ; preds = %if.end22
  %25 = load ptr, ptr %from, align 8, !dbg !107
  %incdec.ptr27 = getelementptr inbounds nuw i8, ptr %25, i32 1, !dbg !107
  store ptr %incdec.ptr27, ptr %from, align 8, !dbg !107
  %26 = load i8, ptr %25, align 1, !dbg !108
  %27 = load ptr, ptr %to, align 8, !dbg !109
  %incdec.ptr28 = getelementptr inbounds nuw i8, ptr %27, i32 1, !dbg !109
  store ptr %incdec.ptr28, ptr %to, align 8, !dbg !109
  store i8 %26, ptr %27, align 1, !dbg !110
  br label %while.cond, !dbg !80, !llvm.loop !111

while.end:                                        ; preds = %while.cond
  %28 = load i64, ptr %size, align 8, !dbg !113
  %29 = load ptr, ptr %to, align 8, !dbg !115
  %30 = load ptr, ptr %user_args, align 8, !dbg !116
  %sub.ptr.lhs.cast29 = ptrtoint ptr %29 to i64, !dbg !117
  %sub.ptr.rhs.cast30 = ptrtoint ptr %30 to i64, !dbg !117
  %sub.ptr.sub31 = sub i64 %sub.ptr.lhs.cast29, %sub.ptr.rhs.cast30, !dbg !117
  %sub32 = sub i64 %28, %sub.ptr.sub31, !dbg !118
  %cmp33 = icmp ult i64 %sub32, 1, !dbg !119
  br i1 %cmp33, label %if.then35, label %if.end36, !dbg !119

if.then35:                                        ; preds = %while.end
  store ptr null, ptr %retval, align 8, !dbg !120
  br label %return, !dbg !120

if.end36:                                         ; preds = %while.end
  %31 = load ptr, ptr %to, align 8, !dbg !122
  %incdec.ptr37 = getelementptr inbounds nuw i8, ptr %31, i32 1, !dbg !122
  store ptr %incdec.ptr37, ptr %to, align 8, !dbg !122
  store i8 32, ptr %31, align 1, !dbg !123
  br label %for.inc38, !dbg !124

for.inc38:                                        ; preds = %if.end36
  %32 = load ptr, ptr %av, align 8, !dbg !125
  %incdec.ptr39 = getelementptr inbounds nuw ptr, ptr %32, i32 1, !dbg !125
  store ptr %incdec.ptr39, ptr %av, align 8, !dbg !125
  br label %for.cond5, !dbg !126, !llvm.loop !127

for.end40:                                        ; preds = %for.cond5
  %33 = load ptr, ptr %to, align 8, !dbg !129
  %incdec.ptr41 = getelementptr inbounds i8, ptr %33, i32 -1, !dbg !129
  store ptr %incdec.ptr41, ptr %to, align 8, !dbg !129
  store i8 0, ptr %incdec.ptr41, align 1, !dbg !130
  %34 = load ptr, ptr %user_args, align 8, !dbg !131
  store ptr %34, ptr %retval, align 8, !dbg !132
  br label %return, !dbg !132

return:                                           ; preds = %for.end40, %if.then35, %if.then25, %if.then
  %35 = load ptr, ptr %retval, align 8, !dbg !133
  ret ptr %35, !dbg !133
}

; Function Attrs: nounwind
declare i64 @strlen(ptr noundef) #1

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #2

; Function Attrs: nounwind willreturn memory(read)
declare i32 @isspace(i32 noundef) #3

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { nounwind "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { allocsize(0) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { nounwind willreturn memory(read) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #4 = { nounwind }
attributes #5 = { allocsize(0) }
attributes #6 = { nounwind willreturn memory(read) }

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
!8 = !DIFile(filename: "unescape_fixed.c", directory: ".", checksumkind: CSK_MD5, checksum: "b3bb7cba2de77e9aa0c50cac3b0b8de1")
!9 = !{!10, !11}
!10 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!11 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!12 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!13 = distinct !DISubprogram(name: "unescape_args_fixed", scope: !8, file: !8, line: 31, type: !14, scopeLine: 32, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !19)
!14 = !DISubroutineType(types: !15)
!15 = !{!16, !18}
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!19 = !{}
!20 = !DILocalVariable(name: "NewArgv", arg: 1, scope: !13, file: !8, line: 31, type: !18)
!21 = !DILocation(line: 31, column: 28, scope: !13)
!22 = !DILocalVariable(name: "to", scope: !13, file: !8, line: 33, type: !16)
!23 = !DILocation(line: 33, column: 12, scope: !13)
!24 = !DILocalVariable(name: "from", scope: !13, file: !8, line: 33, type: !16)
!25 = !DILocation(line: 33, column: 17, scope: !13)
!26 = !DILocalVariable(name: "av", scope: !13, file: !8, line: 33, type: !18)
!27 = !DILocation(line: 33, column: 25, scope: !13)
!28 = !DILocalVariable(name: "size", scope: !13, file: !8, line: 34, type: !29)
!29 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !30, line: 50, baseType: !31)
!30 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "f7981334d28e0c246f35cd24042aa2a4")
!31 = !DIDerivedType(tag: DW_TAG_typedef, name: "__darwin_size_t", file: !32, line: 87, baseType: !33)
!32 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/arm/_types.h", directory: "", checksumkind: CSK_MD5, checksum: "b270144f57ae258d0ce80b8f87be068c")
!33 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!34 = !DILocation(line: 34, column: 13, scope: !13)
!35 = !DILocalVariable(name: "user_args", scope: !13, file: !8, line: 35, type: !16)
!36 = !DILocation(line: 35, column: 12, scope: !13)
!37 = !DILocation(line: 37, column: 16, scope: !38)
!38 = distinct !DILexicalBlock(scope: !13, file: !8, line: 37, column: 6)
!39 = !DILocation(line: 37, column: 26, scope: !38)
!40 = !DILocation(line: 37, column: 34, scope: !38)
!41 = !DILocation(line: 37, column: 24, scope: !38)
!42 = !DILocation(line: 37, column: 11, scope: !38)
!43 = !DILocation(line: 37, column: 40, scope: !44)
!44 = distinct !DILexicalBlock(scope: !38, file: !8, line: 37, column: 6)
!45 = !DILocation(line: 37, column: 39, scope: !44)
!46 = !DILocation(line: 37, column: 6, scope: !38)
!47 = !DILocation(line: 38, column: 19, scope: !44)
!48 = !DILocation(line: 38, column: 18, scope: !44)
!49 = !DILocation(line: 38, column: 11, scope: !44)
!50 = !DILocation(line: 38, column: 23, scope: !44)
!51 = !DILocation(line: 38, column: 8, scope: !44)
!52 = !DILocation(line: 38, column: 3, scope: !44)
!53 = !DILocation(line: 37, column: 46, scope: !44)
!54 = !DILocation(line: 37, column: 6, scope: !44)
!55 = distinct !{!55, !46, !56, !57}
!56 = !DILocation(line: 38, column: 25, scope: !38)
!57 = !{!"llvm.loop.mustprogress"}
!58 = !DILocation(line: 39, column: 10, scope: !59)
!59 = distinct !DILexicalBlock(scope: !13, file: !8, line: 39, column: 10)
!60 = !DILocation(line: 39, column: 15, scope: !59)
!61 = !DILocation(line: 39, column: 20, scope: !59)
!62 = !DILocation(line: 39, column: 43, scope: !59)
!63 = !DILocation(line: 39, column: 36, scope: !59)
!64 = !DILocation(line: 39, column: 34, scope: !59)
!65 = !DILocation(line: 39, column: 50, scope: !59)
!66 = !DILocation(line: 40, column: 3, scope: !67)
!67 = distinct !DILexicalBlock(scope: !59, file: !8, line: 39, column: 59)
!68 = !DILocation(line: 42, column: 13, scope: !69)
!69 = distinct !DILexicalBlock(scope: !13, file: !8, line: 42, column: 3)
!70 = !DILocation(line: 42, column: 11, scope: !69)
!71 = !DILocation(line: 42, column: 29, scope: !69)
!72 = !DILocation(line: 42, column: 37, scope: !69)
!73 = !DILocation(line: 42, column: 27, scope: !69)
!74 = !DILocation(line: 42, column: 8, scope: !69)
!75 = !DILocation(line: 42, column: 51, scope: !76)
!76 = distinct !DILexicalBlock(scope: !69, file: !8, line: 42, column: 3)
!77 = !DILocation(line: 42, column: 50, scope: !76)
!78 = !DILocation(line: 42, column: 48, scope: !76)
!79 = !DILocation(line: 42, column: 3, scope: !69)
!80 = !DILocation(line: 43, column: 7, scope: !81)
!81 = distinct !DILexicalBlock(scope: !76, file: !8, line: 42, column: 62)
!82 = !DILocation(line: 43, column: 15, scope: !81)
!83 = !DILocation(line: 43, column: 14, scope: !81)
!84 = !DILocation(line: 44, column: 8, scope: !85)
!85 = distinct !DILexicalBlock(scope: !86, file: !8, line: 44, column: 8)
!86 = distinct !DILexicalBlock(scope: !81, file: !8, line: 43, column: 21)
!87 = !DILocation(line: 44, column: 16, scope: !85)
!88 = !DILocation(line: 44, column: 24, scope: !85)
!89 = !DILocation(line: 44, column: 27, scope: !85)
!90 = !DILocation(line: 44, column: 35, scope: !85)
!91 = !DILocation(line: 44, column: 43, scope: !85)
!92 = !DILocation(line: 45, column: 29, scope: !85)
!93 = !DILocation(line: 45, column: 14, scope: !85)
!94 = !DILocation(line: 45, column: 6, scope: !85)
!95 = !DILocation(line: 46, column: 12, scope: !96)
!96 = distinct !DILexicalBlock(scope: !85, file: !8, line: 45, column: 39)
!97 = !DILocation(line: 47, column: 4, scope: !96)
!98 = !DILocation(line: 48, column: 8, scope: !99)
!99 = distinct !DILexicalBlock(scope: !86, file: !8, line: 48, column: 8)
!100 = !DILocation(line: 48, column: 16, scope: !99)
!101 = !DILocation(line: 48, column: 21, scope: !99)
!102 = !DILocation(line: 48, column: 19, scope: !99)
!103 = !DILocation(line: 48, column: 13, scope: !99)
!104 = !DILocation(line: 48, column: 32, scope: !99)
!105 = !DILocation(line: 49, column: 8, scope: !106)
!106 = distinct !DILexicalBlock(scope: !99, file: !8, line: 48, column: 37)
!107 = !DILocation(line: 51, column: 17, scope: !86)
!108 = !DILocation(line: 51, column: 12, scope: !86)
!109 = !DILocation(line: 51, column: 7, scope: !86)
!110 = !DILocation(line: 51, column: 10, scope: !86)
!111 = distinct !{!111, !80, !112, !57}
!112 = !DILocation(line: 52, column: 7, scope: !81)
!113 = !DILocation(line: 53, column: 11, scope: !114)
!114 = distinct !DILexicalBlock(scope: !81, file: !8, line: 53, column: 11)
!115 = !DILocation(line: 53, column: 19, scope: !114)
!116 = !DILocation(line: 53, column: 24, scope: !114)
!117 = !DILocation(line: 53, column: 22, scope: !114)
!118 = !DILocation(line: 53, column: 16, scope: !114)
!119 = !DILocation(line: 53, column: 35, scope: !114)
!120 = !DILocation(line: 54, column: 4, scope: !121)
!121 = distinct !DILexicalBlock(scope: !114, file: !8, line: 53, column: 40)
!122 = !DILocation(line: 56, column: 10, scope: !81)
!123 = !DILocation(line: 56, column: 13, scope: !81)
!124 = !DILocation(line: 57, column: 3, scope: !81)
!125 = !DILocation(line: 42, column: 58, scope: !76)
!126 = !DILocation(line: 42, column: 3, scope: !76)
!127 = distinct !{!127, !79, !128, !57}
!128 = !DILocation(line: 57, column: 3, scope: !69)
!129 = !DILocation(line: 58, column: 4, scope: !13)
!130 = !DILocation(line: 58, column: 9, scope: !13)
!131 = !DILocation(line: 59, column: 13, scope: !13)
!132 = !DILocation(line: 59, column: 6, scope: !13)
!133 = !DILocation(line: 60, column: 1, scope: !13)
