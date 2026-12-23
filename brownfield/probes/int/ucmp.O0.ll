; ModuleID = 'ucmp.c'
source_filename = "ucmp.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @ucmp(i32 noundef %x, i32 noundef %y) #0 !dbg !14 {
entry:
  %x.addr = alloca i32, align 4
  %y.addr = alloca i32, align 4
  %u = alloca i32, align 4
  %v = alloca i32, align 4
  store i32 %x, ptr %x.addr, align 4
    #dbg_declare(ptr %x.addr, !21, !DIExpression(), !22)
  store i32 %y, ptr %y.addr, align 4
    #dbg_declare(ptr %y.addr, !23, !DIExpression(), !24)
    #dbg_declare(ptr %u, !25, !DIExpression(), !26)
  %0 = load i32, ptr %x.addr, align 4, !dbg !27
  store i32 %0, ptr %u, align 4, !dbg !26
    #dbg_declare(ptr %v, !28, !DIExpression(), !29)
  %1 = load i32, ptr %y.addr, align 4, !dbg !30
  store i32 %1, ptr %v, align 4, !dbg !29
  %2 = load i32, ptr %u, align 4, !dbg !31
  %3 = load i32, ptr %v, align 4, !dbg !32
  %cmp = icmp ult i32 %2, %3, !dbg !33
  %conv = zext i1 %cmp to i32, !dbg !33
  %4 = load i32, ptr %u, align 4, !dbg !34
  %5 = load i32, ptr %v, align 4, !dbg !35
  %cmp1 = icmp ule i32 %4, %5, !dbg !36
  %conv2 = zext i1 %cmp1 to i32, !dbg !36
  %mul = mul nsw i32 2, %conv2, !dbg !37
  %add = add nsw i32 %conv, %mul, !dbg !38
  %6 = load i32, ptr %u, align 4, !dbg !39
  %7 = load i32, ptr %v, align 4, !dbg !40
  %cmp3 = icmp ugt i32 %6, %7, !dbg !41
  %conv4 = zext i1 %cmp3 to i32, !dbg !41
  %mul5 = mul nsw i32 4, %conv4, !dbg !42
  %add6 = add nsw i32 %add, %mul5, !dbg !43
  %8 = load i32, ptr %u, align 4, !dbg !44
  %9 = load i32, ptr %v, align 4, !dbg !45
  %cmp7 = icmp uge i32 %8, %9, !dbg !46
  %conv8 = zext i1 %cmp7 to i32, !dbg !46
  %mul9 = mul nsw i32 8, %conv8, !dbg !47
  %add10 = add nsw i32 %add6, %mul9, !dbg !48
  ret i32 %add10, !dbg !49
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
!8 = !DIFile(filename: "ucmp.c", directory: ".", checksumkind: CSK_MD5, checksum: "9e464bb884c160f323df11f45a9bc762")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint32_t", file: !11, line: 31, baseType: !12)
!11 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "0254eb80c6b9719ac45c3c1cf872109b")
!12 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "ucmp", scope: !8, file: !8, line: 3, type: !15, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!15 = !DISubroutineType(types: !16)
!16 = !{!17, !17, !17}
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !18, line: 30, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !{}
!21 = !DILocalVariable(name: "x", arg: 1, scope: !14, file: !8, line: 3, type: !17)
!22 = !DILocation(line: 3, column: 22, scope: !14)
!23 = !DILocalVariable(name: "y", arg: 2, scope: !14, file: !8, line: 3, type: !17)
!24 = !DILocation(line: 3, column: 33, scope: !14)
!25 = !DILocalVariable(name: "u", scope: !14, file: !8, line: 4, type: !10)
!26 = !DILocation(line: 4, column: 12, scope: !14)
!27 = !DILocation(line: 4, column: 26, scope: !14)
!28 = !DILocalVariable(name: "v", scope: !14, file: !8, line: 4, type: !10)
!29 = !DILocation(line: 4, column: 29, scope: !14)
!30 = !DILocation(line: 4, column: 43, scope: !14)
!31 = !DILocation(line: 5, column: 11, scope: !14)
!32 = !DILocation(line: 5, column: 15, scope: !14)
!33 = !DILocation(line: 5, column: 13, scope: !14)
!34 = !DILocation(line: 5, column: 25, scope: !14)
!35 = !DILocation(line: 5, column: 30, scope: !14)
!36 = !DILocation(line: 5, column: 27, scope: !14)
!37 = !DILocation(line: 5, column: 22, scope: !14)
!38 = !DILocation(line: 5, column: 18, scope: !14)
!39 = !DILocation(line: 5, column: 40, scope: !14)
!40 = !DILocation(line: 5, column: 44, scope: !14)
!41 = !DILocation(line: 5, column: 42, scope: !14)
!42 = !DILocation(line: 5, column: 37, scope: !14)
!43 = !DILocation(line: 5, column: 33, scope: !14)
!44 = !DILocation(line: 5, column: 54, scope: !14)
!45 = !DILocation(line: 5, column: 59, scope: !14)
!46 = !DILocation(line: 5, column: 56, scope: !14)
!47 = !DILocation(line: 5, column: 51, scope: !14)
!48 = !DILocation(line: 5, column: 47, scope: !14)
!49 = !DILocation(line: 5, column: 3, scope: !14)
