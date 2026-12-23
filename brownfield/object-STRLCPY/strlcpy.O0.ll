; ModuleID = 'strlcpy.c'
source_filename = "strlcpy.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @strlcpy(ptr noundef %dst, ptr noundef %src, i64 noundef %dsize) #0 !dbg !10 {
entry:
  %dst.addr = alloca ptr, align 8
  %src.addr = alloca ptr, align 8
  %dsize.addr = alloca i64, align 8
  %osrc = alloca ptr, align 8
  %nleft = alloca i64, align 8
  store ptr %dst, ptr %dst.addr, align 8
    #dbg_declare(ptr %dst.addr, !21, !DIExpression(), !22)
  store ptr %src, ptr %src.addr, align 8
    #dbg_declare(ptr %src.addr, !23, !DIExpression(), !24)
  store i64 %dsize, ptr %dsize.addr, align 8
    #dbg_declare(ptr %dsize.addr, !25, !DIExpression(), !26)
    #dbg_declare(ptr %osrc, !27, !DIExpression(), !28)
  %0 = load ptr, ptr %src.addr, align 8, !dbg !29
  store ptr %0, ptr %osrc, align 8, !dbg !28
    #dbg_declare(ptr %nleft, !30, !DIExpression(), !31)
  %1 = load i64, ptr %dsize.addr, align 8, !dbg !32
  store i64 %1, ptr %nleft, align 8, !dbg !31
  %2 = load i64, ptr %nleft, align 8, !dbg !33
  %cmp = icmp ne i64 %2, 0, !dbg !35
  br i1 %cmp, label %if.then, label %if.end6, !dbg !35

if.then:                                          ; preds = %entry
  br label %while.cond, !dbg !36

while.cond:                                       ; preds = %if.end, %if.then
  %3 = load i64, ptr %nleft, align 8, !dbg !38
  %dec = add i64 %3, -1, !dbg !38
  store i64 %dec, ptr %nleft, align 8, !dbg !38
  %cmp1 = icmp ne i64 %dec, 0, !dbg !39
  br i1 %cmp1, label %while.body, label %while.end.loopexit, !dbg !36

while.body:                                       ; preds = %while.cond
  %4 = load ptr, ptr %src.addr, align 8, !dbg !40
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %4, i32 1, !dbg !40
  store ptr %incdec.ptr, ptr %src.addr, align 8, !dbg !40
  %5 = load i8, ptr %4, align 1, !dbg !43
  %6 = load ptr, ptr %dst.addr, align 8, !dbg !44
  %incdec.ptr2 = getelementptr inbounds nuw i8, ptr %6, i32 1, !dbg !44
  store ptr %incdec.ptr2, ptr %dst.addr, align 8, !dbg !44
  store i8 %5, ptr %6, align 1, !dbg !45
  %conv = sext i8 %5 to i32, !dbg !46
  %cmp3 = icmp eq i32 %conv, 0, !dbg !47
  br i1 %cmp3, label %if.then5, label %if.end, !dbg !47

if.then5:                                         ; preds = %while.body
  br label %while.end, !dbg !48

if.end:                                           ; preds = %while.body
  br label %while.cond, !dbg !36, !llvm.loop !49

while.end.loopexit:                               ; preds = %while.cond
  br label %while.end, !dbg !52

while.end:                                        ; preds = %while.end.loopexit, %if.then5
  br label %if.end6, !dbg !52

if.end6:                                          ; preds = %while.end, %entry
  %7 = load i64, ptr %nleft, align 8, !dbg !53
  %cmp7 = icmp eq i64 %7, 0, !dbg !55
  br i1 %cmp7, label %if.then9, label %if.end18, !dbg !55

if.then9:                                         ; preds = %if.end6
  %8 = load i64, ptr %dsize.addr, align 8, !dbg !56
  %cmp10 = icmp ne i64 %8, 0, !dbg !59
  br i1 %cmp10, label %if.then12, label %if.end13, !dbg !59

if.then12:                                        ; preds = %if.then9
  %9 = load ptr, ptr %dst.addr, align 8, !dbg !60
  store i8 0, ptr %9, align 1, !dbg !61
  br label %if.end13, !dbg !62

if.end13:                                         ; preds = %if.then12, %if.then9
  br label %while.cond14, !dbg !63

while.cond14:                                     ; preds = %while.body16, %if.end13
  %10 = load ptr, ptr %src.addr, align 8, !dbg !64
  %incdec.ptr15 = getelementptr inbounds nuw i8, ptr %10, i32 1, !dbg !64
  store ptr %incdec.ptr15, ptr %src.addr, align 8, !dbg !64
  %11 = load i8, ptr %10, align 1, !dbg !65
  %tobool = icmp ne i8 %11, 0, !dbg !63
  br i1 %tobool, label %while.body16, label %while.end17, !dbg !63

while.body16:                                     ; preds = %while.cond14
  br label %while.cond14, !dbg !63, !llvm.loop !66

while.end17:                                      ; preds = %while.cond14
  br label %if.end18, !dbg !68

if.end18:                                         ; preds = %while.end17, %if.end6
  %12 = load ptr, ptr %src.addr, align 8, !dbg !69
  %13 = load ptr, ptr %osrc, align 8, !dbg !70
  %sub.ptr.lhs.cast = ptrtoint ptr %12 to i64, !dbg !71
  %sub.ptr.rhs.cast = ptrtoint ptr %13 to i64, !dbg !71
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !71
  %sub = sub nsw i64 %sub.ptr.sub, 1, !dbg !72
  ret i64 %sub, !dbg !73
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
!8 = !DIFile(filename: "strlcpy.c", directory: ".", checksumkind: CSK_MD5, checksum: "783e3e82936cf80ae0aa991ba135a900")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "strlcpy", scope: !8, file: !8, line: 29, type: !11, scopeLine: 30, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !16, !18}
!13 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !15)
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !19, line: 18, baseType: !13)
!19 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!20 = !{}
!21 = !DILocalVariable(name: "dst", arg: 1, scope: !10, file: !8, line: 29, type: !14)
!22 = !DILocation(line: 29, column: 15, scope: !10)
!23 = !DILocalVariable(name: "src", arg: 2, scope: !10, file: !8, line: 29, type: !16)
!24 = !DILocation(line: 29, column: 32, scope: !10)
!25 = !DILocalVariable(name: "dsize", arg: 3, scope: !10, file: !8, line: 29, type: !18)
!26 = !DILocation(line: 29, column: 44, scope: !10)
!27 = !DILocalVariable(name: "osrc", scope: !10, file: !8, line: 31, type: !16)
!28 = !DILocation(line: 31, column: 14, scope: !10)
!29 = !DILocation(line: 31, column: 21, scope: !10)
!30 = !DILocalVariable(name: "nleft", scope: !10, file: !8, line: 32, type: !18)
!31 = !DILocation(line: 32, column: 9, scope: !10)
!32 = !DILocation(line: 32, column: 17, scope: !10)
!33 = !DILocation(line: 35, column: 6, scope: !34)
!34 = distinct !DILexicalBlock(scope: !10, file: !8, line: 35, column: 6)
!35 = !DILocation(line: 35, column: 12, scope: !34)
!36 = !DILocation(line: 36, column: 3, scope: !37)
!37 = distinct !DILexicalBlock(scope: !34, file: !8, line: 35, column: 18)
!38 = !DILocation(line: 36, column: 10, scope: !37)
!39 = !DILocation(line: 36, column: 18, scope: !37)
!40 = !DILocation(line: 37, column: 22, scope: !41)
!41 = distinct !DILexicalBlock(scope: !42, file: !8, line: 37, column: 8)
!42 = distinct !DILexicalBlock(scope: !37, file: !8, line: 36, column: 24)
!43 = !DILocation(line: 37, column: 18, scope: !41)
!44 = !DILocation(line: 37, column: 13, scope: !41)
!45 = !DILocation(line: 37, column: 16, scope: !41)
!46 = !DILocation(line: 37, column: 8, scope: !41)
!47 = !DILocation(line: 37, column: 26, scope: !41)
!48 = !DILocation(line: 38, column: 5, scope: !41)
!49 = distinct !{!49, !36, !50, !51}
!50 = !DILocation(line: 39, column: 3, scope: !37)
!51 = !{!"llvm.loop.mustprogress"}
!52 = !DILocation(line: 40, column: 2, scope: !37)
!53 = !DILocation(line: 43, column: 6, scope: !54)
!54 = distinct !DILexicalBlock(scope: !10, file: !8, line: 43, column: 6)
!55 = !DILocation(line: 43, column: 12, scope: !54)
!56 = !DILocation(line: 44, column: 7, scope: !57)
!57 = distinct !DILexicalBlock(scope: !58, file: !8, line: 44, column: 7)
!58 = distinct !DILexicalBlock(scope: !54, file: !8, line: 43, column: 18)
!59 = !DILocation(line: 44, column: 13, scope: !57)
!60 = !DILocation(line: 45, column: 5, scope: !57)
!61 = !DILocation(line: 45, column: 9, scope: !57)
!62 = !DILocation(line: 45, column: 4, scope: !57)
!63 = !DILocation(line: 46, column: 3, scope: !58)
!64 = !DILocation(line: 46, column: 14, scope: !58)
!65 = !DILocation(line: 46, column: 10, scope: !58)
!66 = distinct !{!66, !63, !67, !51}
!67 = !DILocation(line: 47, column: 4, scope: !58)
!68 = !DILocation(line: 48, column: 2, scope: !58)
!69 = !DILocation(line: 50, column: 9, scope: !10)
!70 = !DILocation(line: 50, column: 15, scope: !10)
!71 = !DILocation(line: 50, column: 13, scope: !10)
!72 = !DILocation(line: 50, column: 20, scope: !10)
!73 = !DILocation(line: 50, column: 2, scope: !10)
