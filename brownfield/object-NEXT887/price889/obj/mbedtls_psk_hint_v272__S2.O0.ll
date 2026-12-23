; ModuleID = 'mbedtls_psk_hint_v272__S2.c'
source_filename = "mbedtls_psk_hint_v272__S2.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @ssl_parse_server_psk_hint(ptr noundef %ssl, ptr noundef %buf, ptr noundef %pi, i64 noundef %endi) #0 !dbg !12 {
entry:
  %retval = alloca i32, align 4
  %ssl.addr = alloca ptr, align 8
  %buf.addr = alloca ptr, align 8
  %pi.addr = alloca ptr, align 8
  %endi.addr = alloca i64, align 8
  %ret = alloca i32, align 4
  %len = alloca i64, align 8
  store ptr %ssl, ptr %ssl.addr, align 8
    #dbg_declare(ptr %ssl.addr, !23, !DIExpression(), !24)
  store ptr %buf, ptr %buf.addr, align 8
    #dbg_declare(ptr %buf.addr, !25, !DIExpression(), !26)
  store ptr %pi, ptr %pi.addr, align 8
    #dbg_declare(ptr %pi.addr, !27, !DIExpression(), !28)
  store i64 %endi, ptr %endi.addr, align 8
    #dbg_declare(ptr %endi.addr, !29, !DIExpression(), !30)
    #dbg_declare(ptr %ret, !31, !DIExpression(), !32)
  store i32 -28800, ptr %ret, align 4, !dbg !32
    #dbg_declare(ptr %len, !33, !DIExpression(), !37)
  %0 = load ptr, ptr %ssl.addr, align 8, !dbg !38
  %1 = load ptr, ptr %pi.addr, align 8, !dbg !39
  %2 = load i64, ptr %1, align 8, !dbg !41
  %3 = load i64, ptr %endi.addr, align 8, !dbg !42
  %sub = sub nsw i64 %3, 2, !dbg !43
  %cmp = icmp sgt i64 %2, %sub, !dbg !44
  br i1 %cmp, label %if.then, label %if.end, !dbg !44

if.then:                                          ; preds = %entry
  br label %do.body, !dbg !45

do.body:                                          ; preds = %if.then
  br label %do.end, !dbg !47

do.end:                                           ; preds = %do.body
  store i32 -31488, ptr %retval, align 4, !dbg !49
  br label %return, !dbg !49

if.end:                                           ; preds = %entry
  %4 = load ptr, ptr %buf.addr, align 8, !dbg !50
  %5 = load ptr, ptr %pi.addr, align 8, !dbg !51
  %6 = load i64, ptr %5, align 8, !dbg !52
  %arrayidx = getelementptr inbounds i8, ptr %4, i64 %6, !dbg !50
  %7 = load i8, ptr %arrayidx, align 1, !dbg !50
  %conv = zext i8 %7 to i32, !dbg !50
  %shl = shl i32 %conv, 8, !dbg !53
  %8 = load ptr, ptr %buf.addr, align 8, !dbg !54
  %9 = load ptr, ptr %pi.addr, align 8, !dbg !55
  %10 = load i64, ptr %9, align 8, !dbg !56
  %add = add nsw i64 %10, 1, !dbg !57
  %arrayidx1 = getelementptr inbounds i8, ptr %8, i64 %add, !dbg !54
  %11 = load i8, ptr %arrayidx1, align 1, !dbg !54
  %conv2 = zext i8 %11 to i32, !dbg !54
  %or = or i32 %shl, %conv2, !dbg !58
  %conv3 = sext i32 %or to i64, !dbg !50
  store i64 %conv3, ptr %len, align 8, !dbg !59
  %12 = load ptr, ptr %pi.addr, align 8, !dbg !60
  %13 = load i64, ptr %12, align 8, !dbg !61
  %add4 = add nsw i64 %13, 2, !dbg !61
  store i64 %add4, ptr %12, align 8, !dbg !61
  %14 = load ptr, ptr %pi.addr, align 8, !dbg !62
  %15 = load i64, ptr %14, align 8, !dbg !64
  %16 = load i64, ptr %endi.addr, align 8, !dbg !65
  %17 = load i64, ptr %len, align 8, !dbg !66
  %sub5 = sub nsw i64 %16, %17, !dbg !67
  %cmp6 = icmp sgt i64 %15, %sub5, !dbg !68
  br i1 %cmp6, label %if.then8, label %if.end11, !dbg !68

if.then8:                                         ; preds = %if.end
  br label %do.body9, !dbg !69

do.body9:                                         ; preds = %if.then8
  br label %do.end10, !dbg !71

do.end10:                                         ; preds = %do.body9
  store i32 -31488, ptr %retval, align 4, !dbg !73
  br label %return, !dbg !73

if.end11:                                         ; preds = %if.end
  %18 = load i64, ptr %len, align 8, !dbg !74
  %19 = load ptr, ptr %pi.addr, align 8, !dbg !75
  %20 = load i64, ptr %19, align 8, !dbg !76
  %add12 = add nsw i64 %20, %18, !dbg !76
  store i64 %add12, ptr %19, align 8, !dbg !76
  store i32 0, ptr %ret, align 4, !dbg !77
  %21 = load i32, ptr %ret, align 4, !dbg !78
  store i32 %21, ptr %retval, align 4, !dbg !79
  br label %return, !dbg !79

return:                                           ; preds = %if.end11, %do.end10, %do.end
  %22 = load i32, ptr %retval, align 4, !dbg !80
  ret i32 %22, !dbg !80
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!11}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "mbedtls_psk_hint_v272__S2.c", directory: ".", checksumkind: CSK_MD5, checksum: "38f02bbbfd0215a0105cb4f0b10f488c")
!9 = !{!10}
!10 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!11 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!12 = distinct !DISubprogram(name: "ssl_parse_server_psk_hint", scope: !8, file: !8, line: 9, type: !13, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !22)
!13 = !DISubroutineType(types: !14)
!14 = !{!15, !16, !19, !21, !10}
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "mbedtls_ssl_context", file: !8, line: 4, baseType: !18)
!18 = !DICompositeType(tag: DW_TAG_structure_type, name: "mbedtls_ssl_context", file: !8, line: 4, flags: DIFlagFwdDecl)
!19 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !20, size: 64)
!20 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!21 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !10, size: 64)
!22 = !{}
!23 = !DILocalVariable(name: "ssl", arg: 1, scope: !12, file: !8, line: 9, type: !16)
!24 = !DILocation(line: 9, column: 53, scope: !12)
!25 = !DILocalVariable(name: "buf", arg: 2, scope: !12, file: !8, line: 10, type: !19)
!26 = !DILocation(line: 10, column: 54, scope: !12)
!27 = !DILocalVariable(name: "pi", arg: 3, scope: !12, file: !8, line: 10, type: !21)
!28 = !DILocation(line: 10, column: 65, scope: !12)
!29 = !DILocalVariable(name: "endi", arg: 4, scope: !12, file: !8, line: 11, type: !10)
!30 = !DILocation(line: 11, column: 44, scope: !12)
!31 = !DILocalVariable(name: "ret", scope: !12, file: !8, line: 13, type: !15)
!32 = !DILocation(line: 13, column: 9, scope: !12)
!33 = !DILocalVariable(name: "len", scope: !12, file: !8, line: 14, type: !34)
!34 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !35, line: 18, baseType: !36)
!35 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!36 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!37 = !DILocation(line: 14, column: 13, scope: !12)
!38 = !DILocation(line: 15, column: 13, scope: !12)
!39 = !DILocation(line: 22, column: 10, scope: !40)
!40 = distinct !DILexicalBlock(scope: !12, file: !8, line: 22, column: 9)
!41 = !DILocation(line: 22, column: 9, scope: !40)
!42 = !DILocation(line: 22, column: 15, scope: !40)
!43 = !DILocation(line: 22, column: 20, scope: !40)
!44 = !DILocation(line: 22, column: 13, scope: !40)
!45 = !DILocation(line: 24, column: 9, scope: !46)
!46 = distinct !DILexicalBlock(scope: !40, file: !8, line: 23, column: 5)
!47 = !DILocation(line: 24, column: 9, scope: !48)
!48 = distinct !DILexicalBlock(scope: !46, file: !8, line: 24, column: 9)
!49 = !DILocation(line: 26, column: 9, scope: !46)
!50 = !DILocation(line: 28, column: 11, scope: !12)
!51 = !DILocation(line: 28, column: 16, scope: !12)
!52 = !DILocation(line: 28, column: 15, scope: !12)
!53 = !DILocation(line: 28, column: 20, scope: !12)
!54 = !DILocation(line: 28, column: 27, scope: !12)
!55 = !DILocation(line: 28, column: 32, scope: !12)
!56 = !DILocation(line: 28, column: 31, scope: !12)
!57 = !DILocation(line: 28, column: 35, scope: !12)
!58 = !DILocation(line: 28, column: 25, scope: !12)
!59 = !DILocation(line: 28, column: 9, scope: !12)
!60 = !DILocation(line: 29, column: 6, scope: !12)
!61 = !DILocation(line: 29, column: 9, scope: !12)
!62 = !DILocation(line: 31, column: 10, scope: !63)
!63 = distinct !DILexicalBlock(scope: !12, file: !8, line: 31, column: 9)
!64 = !DILocation(line: 31, column: 9, scope: !63)
!65 = !DILocation(line: 31, column: 15, scope: !63)
!66 = !DILocation(line: 31, column: 28, scope: !63)
!67 = !DILocation(line: 31, column: 20, scope: !63)
!68 = !DILocation(line: 31, column: 13, scope: !63)
!69 = !DILocation(line: 33, column: 9, scope: !70)
!70 = distinct !DILexicalBlock(scope: !63, file: !8, line: 32, column: 5)
!71 = !DILocation(line: 33, column: 9, scope: !72)
!72 = distinct !DILexicalBlock(scope: !70, file: !8, line: 33, column: 9)
!73 = !DILocation(line: 35, column: 9, scope: !70)
!74 = !DILocation(line: 43, column: 18, scope: !12)
!75 = !DILocation(line: 43, column: 6, scope: !12)
!76 = !DILocation(line: 43, column: 9, scope: !12)
!77 = !DILocation(line: 44, column: 9, scope: !12)
!78 = !DILocation(line: 46, column: 13, scope: !12)
!79 = !DILocation(line: 46, column: 5, scope: !12)
!80 = !DILocation(line: 47, column: 1, scope: !12)
