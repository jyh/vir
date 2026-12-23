; ModuleID = 'mbedtls_psk_hint_v270.c'
source_filename = "mbedtls_psk_hint_v270.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @ssl_parse_server_psk_hint(ptr noundef %ssl, ptr noundef %p, ptr noundef %end) #0 !dbg !10 {
entry:
  %retval = alloca i32, align 4
  %ssl.addr = alloca ptr, align 8
  %p.addr = alloca ptr, align 8
  %end.addr = alloca ptr, align 8
  %ret = alloca i32, align 4
  %len = alloca i64, align 8
  store ptr %ssl, ptr %ssl.addr, align 8
    #dbg_declare(ptr %ssl.addr, !21, !DIExpression(), !22)
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !23, !DIExpression(), !24)
  store ptr %end, ptr %end.addr, align 8
    #dbg_declare(ptr %end.addr, !25, !DIExpression(), !26)
    #dbg_declare(ptr %ret, !27, !DIExpression(), !28)
  store i32 -28800, ptr %ret, align 4, !dbg !28
    #dbg_declare(ptr %len, !29, !DIExpression(), !33)
  %0 = load ptr, ptr %ssl.addr, align 8, !dbg !34
  %1 = load ptr, ptr %p.addr, align 8, !dbg !35
  %2 = load ptr, ptr %1, align 8, !dbg !36
  %arrayidx = getelementptr inbounds i8, ptr %2, i64 0, !dbg !37
  %3 = load i8, ptr %arrayidx, align 1, !dbg !37
  %conv = zext i8 %3 to i32, !dbg !37
  %shl = shl i32 %conv, 8, !dbg !38
  %4 = load ptr, ptr %p.addr, align 8, !dbg !39
  %5 = load ptr, ptr %4, align 8, !dbg !40
  %arrayidx1 = getelementptr inbounds i8, ptr %5, i64 1, !dbg !41
  %6 = load i8, ptr %arrayidx1, align 1, !dbg !41
  %conv2 = zext i8 %6 to i32, !dbg !41
  %or = or i32 %shl, %conv2, !dbg !42
  %conv3 = sext i32 %or to i64, !dbg !37
  store i64 %conv3, ptr %len, align 8, !dbg !43
  %7 = load ptr, ptr %p.addr, align 8, !dbg !44
  %8 = load ptr, ptr %7, align 8, !dbg !45
  %add.ptr = getelementptr inbounds i8, ptr %8, i64 2, !dbg !45
  store ptr %add.ptr, ptr %7, align 8, !dbg !45
  %9 = load ptr, ptr %p.addr, align 8, !dbg !46
  %10 = load ptr, ptr %9, align 8, !dbg !48
  %11 = load i64, ptr %len, align 8, !dbg !49
  %add.ptr4 = getelementptr inbounds nuw i8, ptr %10, i64 %11, !dbg !50
  %12 = load ptr, ptr %end.addr, align 8, !dbg !51
  %cmp = icmp ugt ptr %add.ptr4, %12, !dbg !52
  br i1 %cmp, label %if.then, label %if.end, !dbg !52

if.then:                                          ; preds = %entry
  br label %do.body, !dbg !53

do.body:                                          ; preds = %if.then
  br label %do.end, !dbg !55

do.end:                                           ; preds = %do.body
  store i32 -31488, ptr %retval, align 4, !dbg !57
  br label %return, !dbg !57

if.end:                                           ; preds = %entry
  %13 = load i64, ptr %len, align 8, !dbg !58
  %14 = load ptr, ptr %p.addr, align 8, !dbg !59
  %15 = load ptr, ptr %14, align 8, !dbg !60
  %add.ptr6 = getelementptr inbounds nuw i8, ptr %15, i64 %13, !dbg !60
  store ptr %add.ptr6, ptr %14, align 8, !dbg !60
  store i32 0, ptr %ret, align 4, !dbg !61
  %16 = load i32, ptr %ret, align 4, !dbg !62
  store i32 %16, ptr %retval, align 4, !dbg !63
  br label %return, !dbg !63

return:                                           ; preds = %if.end, %do.end
  %17 = load i32, ptr %retval, align 4, !dbg !64
  ret i32 %17, !dbg !64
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
!8 = !DIFile(filename: "mbedtls_psk_hint_v270.c", directory: ".", checksumkind: CSK_MD5, checksum: "82f0fc69c3ba91eebc0731b1c0ac0804")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "ssl_parse_server_psk_hint", scope: !8, file: !8, line: 8, type: !11, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !17, !18}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_typedef, name: "mbedtls_ssl_context", file: !8, line: 3, baseType: !16)
!16 = !DICompositeType(tag: DW_TAG_structure_type, name: "mbedtls_ssl_context", file: !8, line: 3, flags: DIFlagFwdDecl)
!17 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !18, size: 64)
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !19, size: 64)
!19 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!20 = !{}
!21 = !DILocalVariable(name: "ssl", arg: 1, scope: !10, file: !8, line: 8, type: !14)
!22 = !DILocation(line: 8, column: 53, scope: !10)
!23 = !DILocalVariable(name: "p", arg: 2, scope: !10, file: !8, line: 9, type: !17)
!24 = !DILocation(line: 9, column: 55, scope: !10)
!25 = !DILocalVariable(name: "end", arg: 3, scope: !10, file: !8, line: 10, type: !18)
!26 = !DILocation(line: 10, column: 54, scope: !10)
!27 = !DILocalVariable(name: "ret", scope: !10, file: !8, line: 12, type: !13)
!28 = !DILocation(line: 12, column: 9, scope: !10)
!29 = !DILocalVariable(name: "len", scope: !10, file: !8, line: 13, type: !30)
!30 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !31, line: 18, baseType: !32)
!31 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!32 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!33 = !DILocation(line: 13, column: 13, scope: !10)
!34 = !DILocation(line: 14, column: 13, scope: !10)
!35 = !DILocation(line: 21, column: 13, scope: !10)
!36 = !DILocation(line: 21, column: 12, scope: !10)
!37 = !DILocation(line: 21, column: 11, scope: !10)
!38 = !DILocation(line: 21, column: 19, scope: !10)
!39 = !DILocation(line: 21, column: 28, scope: !10)
!40 = !DILocation(line: 21, column: 27, scope: !10)
!41 = !DILocation(line: 21, column: 26, scope: !10)
!42 = !DILocation(line: 21, column: 24, scope: !10)
!43 = !DILocation(line: 21, column: 9, scope: !10)
!44 = !DILocation(line: 22, column: 6, scope: !10)
!45 = !DILocation(line: 22, column: 8, scope: !10)
!46 = !DILocation(line: 24, column: 11, scope: !47)
!47 = distinct !DILexicalBlock(scope: !10, file: !8, line: 24, column: 9)
!48 = !DILocation(line: 24, column: 10, scope: !47)
!49 = !DILocation(line: 24, column: 16, scope: !47)
!50 = !DILocation(line: 24, column: 14, scope: !47)
!51 = !DILocation(line: 24, column: 22, scope: !47)
!52 = !DILocation(line: 24, column: 20, scope: !47)
!53 = !DILocation(line: 26, column: 9, scope: !54)
!54 = distinct !DILexicalBlock(scope: !47, file: !8, line: 25, column: 5)
!55 = !DILocation(line: 26, column: 9, scope: !56)
!56 = distinct !DILexicalBlock(scope: !54, file: !8, line: 26, column: 9)
!57 = !DILocation(line: 28, column: 9, scope: !54)
!58 = !DILocation(line: 36, column: 11, scope: !10)
!59 = !DILocation(line: 36, column: 6, scope: !10)
!60 = !DILocation(line: 36, column: 8, scope: !10)
!61 = !DILocation(line: 37, column: 9, scope: !10)
!62 = !DILocation(line: 39, column: 13, scope: !10)
!63 = !DILocation(line: 39, column: 5, scope: !10)
!64 = !DILocation(line: 40, column: 1, scope: !10)
