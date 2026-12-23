; ModuleID = 'copy_len.c'
source_filename = "copy_len.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @copy_len(ptr noundef %src, i32 noundef %n) #0 !dbg !14 {
entry:
  %retval = alloca i32, align 4
  %src.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %buf = alloca [16 x i8], align 1
  %len = alloca i64, align 8
  %s = alloca i32, align 4
  %i = alloca i64, align 8
  store ptr %src, ptr %src.addr, align 8
    #dbg_declare(ptr %src.addr, !26, !DIExpression(), !27)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !28, !DIExpression(), !29)
    #dbg_declare(ptr %buf, !30, !DIExpression(), !34)
  %0 = load i32, ptr %n.addr, align 4, !dbg !35
  %cmp = icmp sgt i32 %0, 16, !dbg !37
  br i1 %cmp, label %if.then, label %if.end, !dbg !37

if.then:                                          ; preds = %entry
  store i32 16, ptr %n.addr, align 4, !dbg !38
  br label %if.end, !dbg !39

if.end:                                           ; preds = %if.then, %entry
    #dbg_declare(ptr %len, !40, !DIExpression(), !44)
  %1 = load i32, ptr %n.addr, align 4, !dbg !45
  %conv = zext i32 %1 to i64, !dbg !46
  store i64 %conv, ptr %len, align 8, !dbg !44
  %2 = load i64, ptr %len, align 8, !dbg !47
  %cmp1 = icmp slt i64 %2, 0, !dbg !49
  br i1 %cmp1, label %if.then3, label %if.end4, !dbg !49

if.then3:                                         ; preds = %if.end
  store i32 -1, ptr %retval, align 4, !dbg !50
  br label %return, !dbg !50

if.end4:                                          ; preds = %if.end
    #dbg_declare(ptr %s, !51, !DIExpression(), !52)
  store i32 0, ptr %s, align 4, !dbg !52
    #dbg_declare(ptr %i, !53, !DIExpression(), !55)
  store i64 0, ptr %i, align 8, !dbg !55
  br label %for.cond, !dbg !56

for.cond:                                         ; preds = %for.inc, %if.end4
  %3 = load i64, ptr %i, align 8, !dbg !57
  %4 = load i64, ptr %len, align 8, !dbg !59
  %cmp5 = icmp slt i64 %3, %4, !dbg !60
  br i1 %cmp5, label %for.body, label %for.end, !dbg !61

for.body:                                         ; preds = %for.cond
  %5 = load ptr, ptr %src.addr, align 8, !dbg !62
  %6 = load i64, ptr %i, align 8, !dbg !64
  %arrayidx = getelementptr inbounds i8, ptr %5, i64 %6, !dbg !62
  %7 = load i8, ptr %arrayidx, align 1, !dbg !62
  %8 = load i64, ptr %i, align 8, !dbg !65
  %arrayidx7 = getelementptr inbounds [16 x i8], ptr %buf, i64 0, i64 %8, !dbg !66
  store i8 %7, ptr %arrayidx7, align 1, !dbg !67
  %9 = load i64, ptr %i, align 8, !dbg !68
  %arrayidx8 = getelementptr inbounds [16 x i8], ptr %buf, i64 0, i64 %9, !dbg !69
  %10 = load i8, ptr %arrayidx8, align 1, !dbg !69
  %conv9 = zext i8 %10 to i32, !dbg !69
  %11 = load i32, ptr %s, align 4, !dbg !70
  %add = add nsw i32 %11, %conv9, !dbg !70
  store i32 %add, ptr %s, align 4, !dbg !70
  br label %for.inc, !dbg !71

for.inc:                                          ; preds = %for.body
  %12 = load i64, ptr %i, align 8, !dbg !72
  %inc = add nsw i64 %12, 1, !dbg !72
  store i64 %inc, ptr %i, align 8, !dbg !72
  br label %for.cond, !dbg !73, !llvm.loop !74

for.end:                                          ; preds = %for.cond
  %13 = load i32, ptr %s, align 4, !dbg !77
  store i32 %13, ptr %retval, align 4, !dbg !78
  br label %return, !dbg !78

return:                                           ; preds = %for.end, %if.then3
  %14 = load i32, ptr %retval, align 4, !dbg !79
  ret i32 %14, !dbg !79
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!13}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "copy_len.c", directory: ".", checksumkind: CSK_MD5, checksum: "a85c55e7c3745b1eadcf4c8f9c2a1c33")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint32_t", file: !11, line: 31, baseType: !12)
!11 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "0254eb80c6b9719ac45c3c1cf872109b")
!12 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "copy_len", scope: !8, file: !8, line: 5, type: !15, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !25)
!15 = !DISubroutineType(types: !16)
!16 = !{!17, !20, !17}
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !18, line: 30, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !21, size: 64)
!21 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !22)
!22 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !23, line: 31, baseType: !24)
!23 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!24 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!25 = !{}
!26 = !DILocalVariable(name: "src", arg: 1, scope: !14, file: !8, line: 5, type: !20)
!27 = !DILocation(line: 5, column: 33, scope: !14)
!28 = !DILocalVariable(name: "n", arg: 2, scope: !14, file: !8, line: 5, type: !17)
!29 = !DILocation(line: 5, column: 46, scope: !14)
!30 = !DILocalVariable(name: "buf", scope: !14, file: !8, line: 6, type: !31)
!31 = !DICompositeType(tag: DW_TAG_array_type, baseType: !22, size: 128, elements: !32)
!32 = !{!33}
!33 = !DISubrange(count: 16)
!34 = !DILocation(line: 6, column: 11, scope: !14)
!35 = !DILocation(line: 7, column: 7, scope: !36)
!36 = distinct !DILexicalBlock(scope: !14, file: !8, line: 7, column: 7)
!37 = !DILocation(line: 7, column: 9, scope: !36)
!38 = !DILocation(line: 7, column: 17, scope: !36)
!39 = !DILocation(line: 7, column: 15, scope: !36)
!40 = !DILocalVariable(name: "len", scope: !14, file: !8, line: 8, type: !41)
!41 = !DIDerivedType(tag: DW_TAG_typedef, name: "int64_t", file: !42, line: 30, baseType: !43)
!42 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int64_t.h", directory: "", checksumkind: CSK_MD5, checksum: "e6d85c1a9e23dbf7518ce3b162aac800")
!43 = !DIBasicType(name: "long long", size: 64, encoding: DW_ATE_signed)
!44 = !DILocation(line: 8, column: 11, scope: !14)
!45 = !DILocation(line: 8, column: 27, scope: !14)
!46 = !DILocation(line: 8, column: 17, scope: !14)
!47 = !DILocation(line: 9, column: 7, scope: !48)
!48 = distinct !DILexicalBlock(scope: !14, file: !8, line: 9, column: 7)
!49 = !DILocation(line: 9, column: 11, scope: !48)
!50 = !DILocation(line: 9, column: 16, scope: !48)
!51 = !DILocalVariable(name: "s", scope: !14, file: !8, line: 10, type: !17)
!52 = !DILocation(line: 10, column: 11, scope: !14)
!53 = !DILocalVariable(name: "i", scope: !54, file: !8, line: 11, type: !41)
!54 = distinct !DILexicalBlock(scope: !14, file: !8, line: 11, column: 3)
!55 = !DILocation(line: 11, column: 16, scope: !54)
!56 = !DILocation(line: 11, column: 8, scope: !54)
!57 = !DILocation(line: 11, column: 23, scope: !58)
!58 = distinct !DILexicalBlock(scope: !54, file: !8, line: 11, column: 3)
!59 = !DILocation(line: 11, column: 27, scope: !58)
!60 = !DILocation(line: 11, column: 25, scope: !58)
!61 = !DILocation(line: 11, column: 3, scope: !54)
!62 = !DILocation(line: 11, column: 48, scope: !63)
!63 = distinct !DILexicalBlock(scope: !58, file: !8, line: 11, column: 37)
!64 = !DILocation(line: 11, column: 52, scope: !63)
!65 = !DILocation(line: 11, column: 43, scope: !63)
!66 = !DILocation(line: 11, column: 39, scope: !63)
!67 = !DILocation(line: 11, column: 46, scope: !63)
!68 = !DILocation(line: 11, column: 65, scope: !63)
!69 = !DILocation(line: 11, column: 61, scope: !63)
!70 = !DILocation(line: 11, column: 58, scope: !63)
!71 = !DILocation(line: 11, column: 69, scope: !63)
!72 = !DILocation(line: 11, column: 33, scope: !58)
!73 = !DILocation(line: 11, column: 3, scope: !58)
!74 = distinct !{!74, !61, !75, !76}
!75 = !DILocation(line: 11, column: 69, scope: !54)
!76 = !{!"llvm.loop.mustprogress"}
!77 = !DILocation(line: 12, column: 10, scope: !14)
!78 = !DILocation(line: 12, column: 3, scope: !14)
!79 = !DILocation(line: 13, column: 1, scope: !14)
