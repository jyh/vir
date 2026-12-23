; ModuleID = 'crc32_z_V1.c'
source_filename = "crc32_z_V1.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @crc32_z_V1(i64 noundef %crc, ptr noundef %buf, i64 noundef %len, ptr noundef %crc_table) #0 !dbg !10 {
entry:
  %retval = alloca i64, align 8
  %crc.addr = alloca i64, align 8
  %buf.addr = alloca ptr, align 8
  %len.addr = alloca i64, align 8
  %crc_table.addr = alloca ptr, align 8
  store i64 %crc, ptr %crc.addr, align 8
    #dbg_declare(ptr %crc.addr, !26, !DIExpression(), !27)
  store ptr %buf, ptr %buf.addr, align 8
    #dbg_declare(ptr %buf.addr, !28, !DIExpression(), !29)
  store i64 %len, ptr %len.addr, align 8
    #dbg_declare(ptr %len.addr, !30, !DIExpression(), !31)
  store ptr %crc_table, ptr %crc_table.addr, align 8
    #dbg_declare(ptr %crc_table.addr, !32, !DIExpression(), !33)
  %0 = load ptr, ptr %buf.addr, align 8, !dbg !34
  %cmp = icmp eq ptr %0, null, !dbg !36
  br i1 %cmp, label %if.then, label %if.end, !dbg !36

if.then:                                          ; preds = %entry
  store i64 0, ptr %retval, align 8, !dbg !37
  br label %return, !dbg !37

if.end:                                           ; preds = %entry
  %1 = load i64, ptr %crc.addr, align 8, !dbg !38
  %not = xor i64 %1, -1, !dbg !39
  %and = and i64 %not, 4294967295, !dbg !40
  store i64 %and, ptr %crc.addr, align 8, !dbg !41
  br label %while.cond, !dbg !42

while.cond:                                       ; preds = %while.body, %if.end
  %2 = load i64, ptr %len.addr, align 8, !dbg !43
  %cmp1 = icmp uge i64 %2, 8, !dbg !44
  br i1 %cmp1, label %while.body, label %while.end, !dbg !42

while.body:                                       ; preds = %while.cond
  %3 = load i64, ptr %len.addr, align 8, !dbg !45
  %sub = sub i64 %3, 8, !dbg !45
  store i64 %sub, ptr %len.addr, align 8, !dbg !45
  %4 = load i64, ptr %crc.addr, align 8, !dbg !47
  %shr = lshr i64 %4, 8, !dbg !48
  %5 = load ptr, ptr %crc_table.addr, align 8, !dbg !49
  %6 = load i64, ptr %crc.addr, align 8, !dbg !50
  %7 = load ptr, ptr %buf.addr, align 8, !dbg !51
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %7, i32 1, !dbg !51
  store ptr %incdec.ptr, ptr %buf.addr, align 8, !dbg !51
  %8 = load i8, ptr %7, align 1, !dbg !52
  %conv = zext i8 %8 to i64, !dbg !52
  %xor = xor i64 %6, %conv, !dbg !53
  %and2 = and i64 %xor, 255, !dbg !54
  %arrayidx = getelementptr inbounds nuw i32, ptr %5, i64 %and2, !dbg !49
  %9 = load i32, ptr %arrayidx, align 4, !dbg !49
  %conv3 = zext i32 %9 to i64, !dbg !49
  %xor4 = xor i64 %shr, %conv3, !dbg !55
  store i64 %xor4, ptr %crc.addr, align 8, !dbg !56
  %10 = load i64, ptr %crc.addr, align 8, !dbg !57
  %shr5 = lshr i64 %10, 8, !dbg !58
  %11 = load ptr, ptr %crc_table.addr, align 8, !dbg !59
  %12 = load i64, ptr %crc.addr, align 8, !dbg !60
  %13 = load ptr, ptr %buf.addr, align 8, !dbg !61
  %incdec.ptr6 = getelementptr inbounds nuw i8, ptr %13, i32 1, !dbg !61
  store ptr %incdec.ptr6, ptr %buf.addr, align 8, !dbg !61
  %14 = load i8, ptr %13, align 1, !dbg !62
  %conv7 = zext i8 %14 to i64, !dbg !62
  %xor8 = xor i64 %12, %conv7, !dbg !63
  %and9 = and i64 %xor8, 255, !dbg !64
  %arrayidx10 = getelementptr inbounds nuw i32, ptr %11, i64 %and9, !dbg !59
  %15 = load i32, ptr %arrayidx10, align 4, !dbg !59
  %conv11 = zext i32 %15 to i64, !dbg !59
  %xor12 = xor i64 %shr5, %conv11, !dbg !65
  store i64 %xor12, ptr %crc.addr, align 8, !dbg !66
  %16 = load i64, ptr %crc.addr, align 8, !dbg !67
  %shr13 = lshr i64 %16, 8, !dbg !68
  %17 = load ptr, ptr %crc_table.addr, align 8, !dbg !69
  %18 = load i64, ptr %crc.addr, align 8, !dbg !70
  %19 = load ptr, ptr %buf.addr, align 8, !dbg !71
  %incdec.ptr14 = getelementptr inbounds nuw i8, ptr %19, i32 1, !dbg !71
  store ptr %incdec.ptr14, ptr %buf.addr, align 8, !dbg !71
  %20 = load i8, ptr %19, align 1, !dbg !72
  %conv15 = zext i8 %20 to i64, !dbg !72
  %xor16 = xor i64 %18, %conv15, !dbg !73
  %and17 = and i64 %xor16, 255, !dbg !74
  %arrayidx18 = getelementptr inbounds nuw i32, ptr %17, i64 %and17, !dbg !69
  %21 = load i32, ptr %arrayidx18, align 4, !dbg !69
  %conv19 = zext i32 %21 to i64, !dbg !69
  %xor20 = xor i64 %shr13, %conv19, !dbg !75
  store i64 %xor20, ptr %crc.addr, align 8, !dbg !76
  %22 = load i64, ptr %crc.addr, align 8, !dbg !77
  %shr21 = lshr i64 %22, 8, !dbg !78
  %23 = load ptr, ptr %crc_table.addr, align 8, !dbg !79
  %24 = load i64, ptr %crc.addr, align 8, !dbg !80
  %25 = load ptr, ptr %buf.addr, align 8, !dbg !81
  %incdec.ptr22 = getelementptr inbounds nuw i8, ptr %25, i32 1, !dbg !81
  store ptr %incdec.ptr22, ptr %buf.addr, align 8, !dbg !81
  %26 = load i8, ptr %25, align 1, !dbg !82
  %conv23 = zext i8 %26 to i64, !dbg !82
  %xor24 = xor i64 %24, %conv23, !dbg !83
  %and25 = and i64 %xor24, 255, !dbg !84
  %arrayidx26 = getelementptr inbounds nuw i32, ptr %23, i64 %and25, !dbg !79
  %27 = load i32, ptr %arrayidx26, align 4, !dbg !79
  %conv27 = zext i32 %27 to i64, !dbg !79
  %xor28 = xor i64 %shr21, %conv27, !dbg !85
  store i64 %xor28, ptr %crc.addr, align 8, !dbg !86
  %28 = load i64, ptr %crc.addr, align 8, !dbg !87
  %shr29 = lshr i64 %28, 8, !dbg !88
  %29 = load ptr, ptr %crc_table.addr, align 8, !dbg !89
  %30 = load i64, ptr %crc.addr, align 8, !dbg !90
  %31 = load ptr, ptr %buf.addr, align 8, !dbg !91
  %incdec.ptr30 = getelementptr inbounds nuw i8, ptr %31, i32 1, !dbg !91
  store ptr %incdec.ptr30, ptr %buf.addr, align 8, !dbg !91
  %32 = load i8, ptr %31, align 1, !dbg !92
  %conv31 = zext i8 %32 to i64, !dbg !92
  %xor32 = xor i64 %30, %conv31, !dbg !93
  %and33 = and i64 %xor32, 255, !dbg !94
  %arrayidx34 = getelementptr inbounds nuw i32, ptr %29, i64 %and33, !dbg !89
  %33 = load i32, ptr %arrayidx34, align 4, !dbg !89
  %conv35 = zext i32 %33 to i64, !dbg !89
  %xor36 = xor i64 %shr29, %conv35, !dbg !95
  store i64 %xor36, ptr %crc.addr, align 8, !dbg !96
  %34 = load i64, ptr %crc.addr, align 8, !dbg !97
  %shr37 = lshr i64 %34, 8, !dbg !98
  %35 = load ptr, ptr %crc_table.addr, align 8, !dbg !99
  %36 = load i64, ptr %crc.addr, align 8, !dbg !100
  %37 = load ptr, ptr %buf.addr, align 8, !dbg !101
  %incdec.ptr38 = getelementptr inbounds nuw i8, ptr %37, i32 1, !dbg !101
  store ptr %incdec.ptr38, ptr %buf.addr, align 8, !dbg !101
  %38 = load i8, ptr %37, align 1, !dbg !102
  %conv39 = zext i8 %38 to i64, !dbg !102
  %xor40 = xor i64 %36, %conv39, !dbg !103
  %and41 = and i64 %xor40, 255, !dbg !104
  %arrayidx42 = getelementptr inbounds nuw i32, ptr %35, i64 %and41, !dbg !99
  %39 = load i32, ptr %arrayidx42, align 4, !dbg !99
  %conv43 = zext i32 %39 to i64, !dbg !99
  %xor44 = xor i64 %shr37, %conv43, !dbg !105
  store i64 %xor44, ptr %crc.addr, align 8, !dbg !106
  %40 = load i64, ptr %crc.addr, align 8, !dbg !107
  %shr45 = lshr i64 %40, 8, !dbg !108
  %41 = load ptr, ptr %crc_table.addr, align 8, !dbg !109
  %42 = load i64, ptr %crc.addr, align 8, !dbg !110
  %43 = load ptr, ptr %buf.addr, align 8, !dbg !111
  %incdec.ptr46 = getelementptr inbounds nuw i8, ptr %43, i32 1, !dbg !111
  store ptr %incdec.ptr46, ptr %buf.addr, align 8, !dbg !111
  %44 = load i8, ptr %43, align 1, !dbg !112
  %conv47 = zext i8 %44 to i64, !dbg !112
  %xor48 = xor i64 %42, %conv47, !dbg !113
  %and49 = and i64 %xor48, 255, !dbg !114
  %arrayidx50 = getelementptr inbounds nuw i32, ptr %41, i64 %and49, !dbg !109
  %45 = load i32, ptr %arrayidx50, align 4, !dbg !109
  %conv51 = zext i32 %45 to i64, !dbg !109
  %xor52 = xor i64 %shr45, %conv51, !dbg !115
  store i64 %xor52, ptr %crc.addr, align 8, !dbg !116
  %46 = load i64, ptr %crc.addr, align 8, !dbg !117
  %shr53 = lshr i64 %46, 8, !dbg !118
  %47 = load ptr, ptr %crc_table.addr, align 8, !dbg !119
  %48 = load i64, ptr %crc.addr, align 8, !dbg !120
  %49 = load ptr, ptr %buf.addr, align 8, !dbg !121
  %incdec.ptr54 = getelementptr inbounds nuw i8, ptr %49, i32 1, !dbg !121
  store ptr %incdec.ptr54, ptr %buf.addr, align 8, !dbg !121
  %50 = load i8, ptr %49, align 1, !dbg !122
  %conv55 = zext i8 %50 to i64, !dbg !122
  %xor56 = xor i64 %48, %conv55, !dbg !123
  %and57 = and i64 %xor56, 255, !dbg !124
  %arrayidx58 = getelementptr inbounds nuw i32, ptr %47, i64 %and57, !dbg !119
  %51 = load i32, ptr %arrayidx58, align 4, !dbg !119
  %conv59 = zext i32 %51 to i64, !dbg !119
  %xor60 = xor i64 %shr53, %conv59, !dbg !125
  store i64 %xor60, ptr %crc.addr, align 8, !dbg !126
  br label %while.cond, !dbg !42, !llvm.loop !127

while.end:                                        ; preds = %while.cond
  br label %while.cond61, !dbg !130

while.cond61:                                     ; preds = %while.body62, %while.end
  %52 = load i64, ptr %len.addr, align 8, !dbg !131
  %tobool = icmp ne i64 %52, 0, !dbg !130
  br i1 %tobool, label %while.body62, label %while.end71, !dbg !130

while.body62:                                     ; preds = %while.cond61
  %53 = load i64, ptr %len.addr, align 8, !dbg !132
  %dec = add i64 %53, -1, !dbg !132
  store i64 %dec, ptr %len.addr, align 8, !dbg !132
  %54 = load i64, ptr %crc.addr, align 8, !dbg !134
  %shr63 = lshr i64 %54, 8, !dbg !135
  %55 = load ptr, ptr %crc_table.addr, align 8, !dbg !136
  %56 = load i64, ptr %crc.addr, align 8, !dbg !137
  %57 = load ptr, ptr %buf.addr, align 8, !dbg !138
  %incdec.ptr64 = getelementptr inbounds nuw i8, ptr %57, i32 1, !dbg !138
  store ptr %incdec.ptr64, ptr %buf.addr, align 8, !dbg !138
  %58 = load i8, ptr %57, align 1, !dbg !139
  %conv65 = zext i8 %58 to i64, !dbg !139
  %xor66 = xor i64 %56, %conv65, !dbg !140
  %and67 = and i64 %xor66, 255, !dbg !141
  %arrayidx68 = getelementptr inbounds nuw i32, ptr %55, i64 %and67, !dbg !136
  %59 = load i32, ptr %arrayidx68, align 4, !dbg !136
  %conv69 = zext i32 %59 to i64, !dbg !136
  %xor70 = xor i64 %shr63, %conv69, !dbg !142
  store i64 %xor70, ptr %crc.addr, align 8, !dbg !143
  br label %while.cond61, !dbg !130, !llvm.loop !144

while.end71:                                      ; preds = %while.cond61
  %60 = load i64, ptr %crc.addr, align 8, !dbg !146
  %xor72 = xor i64 %60, 4294967295, !dbg !147
  store i64 %xor72, ptr %retval, align 8, !dbg !148
  br label %return, !dbg !148

return:                                           ; preds = %while.end71, %if.then
  %61 = load i64, ptr %retval, align 8, !dbg !149
  ret i64 %61, !dbg !149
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
!8 = !DIFile(filename: "crc32_z_V1.c", directory: ".", checksumkind: CSK_MD5, checksum: "5e8792e87180dea8aea51e0fc89ae8a3")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "crc32_z_V1", scope: !8, file: !8, line: 15, type: !11, scopeLine: 16, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !25)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !15, !18, !21}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "uLong", file: !8, line: 7, baseType: !14)
!14 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !17)
!17 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "z_size_t", file: !8, line: 8, baseType: !19)
!19 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !20, line: 18, baseType: !14)
!20 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!21 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !22, size: 64)
!22 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !23)
!23 = !DIDerivedType(tag: DW_TAG_typedef, name: "z_crc_t", file: !8, line: 9, baseType: !24)
!24 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!25 = !{}
!26 = !DILocalVariable(name: "crc", arg: 1, scope: !10, file: !8, line: 15, type: !13)
!27 = !DILocation(line: 15, column: 32, scope: !10)
!28 = !DILocalVariable(name: "buf", arg: 2, scope: !10, file: !8, line: 15, type: !15)
!29 = !DILocation(line: 15, column: 62, scope: !10)
!30 = !DILocalVariable(name: "len", arg: 3, scope: !10, file: !8, line: 15, type: !18)
!31 = !DILocation(line: 15, column: 76, scope: !10)
!32 = !DILocalVariable(name: "crc_table", arg: 4, scope: !10, file: !8, line: 16, type: !21)
!33 = !DILocation(line: 16, column: 40, scope: !10)
!34 = !DILocation(line: 18, column: 9, scope: !35)
!35 = distinct !DILexicalBlock(scope: !10, file: !8, line: 18, column: 9)
!36 = !DILocation(line: 18, column: 13, scope: !35)
!37 = !DILocation(line: 18, column: 24, scope: !35)
!38 = !DILocation(line: 22, column: 13, scope: !10)
!39 = !DILocation(line: 22, column: 12, scope: !10)
!40 = !DILocation(line: 22, column: 18, scope: !10)
!41 = !DILocation(line: 22, column: 9, scope: !10)
!42 = !DILocation(line: 25, column: 5, scope: !10)
!43 = !DILocation(line: 25, column: 12, scope: !10)
!44 = !DILocation(line: 25, column: 16, scope: !10)
!45 = !DILocation(line: 26, column: 13, scope: !46)
!46 = distinct !DILexicalBlock(scope: !10, file: !8, line: 25, column: 22)
!47 = !DILocation(line: 27, column: 16, scope: !46)
!48 = !DILocation(line: 27, column: 20, scope: !46)
!49 = !DILocation(line: 27, column: 28, scope: !46)
!50 = !DILocation(line: 27, column: 39, scope: !46)
!51 = !DILocation(line: 27, column: 49, scope: !46)
!52 = !DILocation(line: 27, column: 45, scope: !46)
!53 = !DILocation(line: 27, column: 43, scope: !46)
!54 = !DILocation(line: 27, column: 53, scope: !46)
!55 = !DILocation(line: 27, column: 26, scope: !46)
!56 = !DILocation(line: 27, column: 13, scope: !46)
!57 = !DILocation(line: 28, column: 16, scope: !46)
!58 = !DILocation(line: 28, column: 20, scope: !46)
!59 = !DILocation(line: 28, column: 28, scope: !46)
!60 = !DILocation(line: 28, column: 39, scope: !46)
!61 = !DILocation(line: 28, column: 49, scope: !46)
!62 = !DILocation(line: 28, column: 45, scope: !46)
!63 = !DILocation(line: 28, column: 43, scope: !46)
!64 = !DILocation(line: 28, column: 53, scope: !46)
!65 = !DILocation(line: 28, column: 26, scope: !46)
!66 = !DILocation(line: 28, column: 13, scope: !46)
!67 = !DILocation(line: 29, column: 16, scope: !46)
!68 = !DILocation(line: 29, column: 20, scope: !46)
!69 = !DILocation(line: 29, column: 28, scope: !46)
!70 = !DILocation(line: 29, column: 39, scope: !46)
!71 = !DILocation(line: 29, column: 49, scope: !46)
!72 = !DILocation(line: 29, column: 45, scope: !46)
!73 = !DILocation(line: 29, column: 43, scope: !46)
!74 = !DILocation(line: 29, column: 53, scope: !46)
!75 = !DILocation(line: 29, column: 26, scope: !46)
!76 = !DILocation(line: 29, column: 13, scope: !46)
!77 = !DILocation(line: 30, column: 16, scope: !46)
!78 = !DILocation(line: 30, column: 20, scope: !46)
!79 = !DILocation(line: 30, column: 28, scope: !46)
!80 = !DILocation(line: 30, column: 39, scope: !46)
!81 = !DILocation(line: 30, column: 49, scope: !46)
!82 = !DILocation(line: 30, column: 45, scope: !46)
!83 = !DILocation(line: 30, column: 43, scope: !46)
!84 = !DILocation(line: 30, column: 53, scope: !46)
!85 = !DILocation(line: 30, column: 26, scope: !46)
!86 = !DILocation(line: 30, column: 13, scope: !46)
!87 = !DILocation(line: 31, column: 16, scope: !46)
!88 = !DILocation(line: 31, column: 20, scope: !46)
!89 = !DILocation(line: 31, column: 28, scope: !46)
!90 = !DILocation(line: 31, column: 39, scope: !46)
!91 = !DILocation(line: 31, column: 49, scope: !46)
!92 = !DILocation(line: 31, column: 45, scope: !46)
!93 = !DILocation(line: 31, column: 43, scope: !46)
!94 = !DILocation(line: 31, column: 53, scope: !46)
!95 = !DILocation(line: 31, column: 26, scope: !46)
!96 = !DILocation(line: 31, column: 13, scope: !46)
!97 = !DILocation(line: 32, column: 16, scope: !46)
!98 = !DILocation(line: 32, column: 20, scope: !46)
!99 = !DILocation(line: 32, column: 28, scope: !46)
!100 = !DILocation(line: 32, column: 39, scope: !46)
!101 = !DILocation(line: 32, column: 49, scope: !46)
!102 = !DILocation(line: 32, column: 45, scope: !46)
!103 = !DILocation(line: 32, column: 43, scope: !46)
!104 = !DILocation(line: 32, column: 53, scope: !46)
!105 = !DILocation(line: 32, column: 26, scope: !46)
!106 = !DILocation(line: 32, column: 13, scope: !46)
!107 = !DILocation(line: 33, column: 16, scope: !46)
!108 = !DILocation(line: 33, column: 20, scope: !46)
!109 = !DILocation(line: 33, column: 28, scope: !46)
!110 = !DILocation(line: 33, column: 39, scope: !46)
!111 = !DILocation(line: 33, column: 49, scope: !46)
!112 = !DILocation(line: 33, column: 45, scope: !46)
!113 = !DILocation(line: 33, column: 43, scope: !46)
!114 = !DILocation(line: 33, column: 53, scope: !46)
!115 = !DILocation(line: 33, column: 26, scope: !46)
!116 = !DILocation(line: 33, column: 13, scope: !46)
!117 = !DILocation(line: 34, column: 16, scope: !46)
!118 = !DILocation(line: 34, column: 20, scope: !46)
!119 = !DILocation(line: 34, column: 28, scope: !46)
!120 = !DILocation(line: 34, column: 39, scope: !46)
!121 = !DILocation(line: 34, column: 49, scope: !46)
!122 = !DILocation(line: 34, column: 45, scope: !46)
!123 = !DILocation(line: 34, column: 43, scope: !46)
!124 = !DILocation(line: 34, column: 53, scope: !46)
!125 = !DILocation(line: 34, column: 26, scope: !46)
!126 = !DILocation(line: 34, column: 13, scope: !46)
!127 = distinct !{!127, !42, !128, !129}
!128 = !DILocation(line: 35, column: 5, scope: !10)
!129 = !{!"llvm.loop.mustprogress"}
!130 = !DILocation(line: 36, column: 5, scope: !10)
!131 = !DILocation(line: 36, column: 12, scope: !10)
!132 = !DILocation(line: 37, column: 12, scope: !133)
!133 = distinct !DILexicalBlock(scope: !10, file: !8, line: 36, column: 17)
!134 = !DILocation(line: 38, column: 16, scope: !133)
!135 = !DILocation(line: 38, column: 20, scope: !133)
!136 = !DILocation(line: 38, column: 28, scope: !133)
!137 = !DILocation(line: 38, column: 39, scope: !133)
!138 = !DILocation(line: 38, column: 49, scope: !133)
!139 = !DILocation(line: 38, column: 45, scope: !133)
!140 = !DILocation(line: 38, column: 43, scope: !133)
!141 = !DILocation(line: 38, column: 53, scope: !133)
!142 = !DILocation(line: 38, column: 26, scope: !133)
!143 = !DILocation(line: 38, column: 13, scope: !133)
!144 = distinct !{!144, !130, !145, !129}
!145 = !DILocation(line: 39, column: 5, scope: !10)
!146 = !DILocation(line: 42, column: 12, scope: !10)
!147 = !DILocation(line: 42, column: 16, scope: !10)
!148 = !DILocation(line: 42, column: 5, scope: !10)
!149 = !DILocation(line: 43, column: 1, scope: !10)
