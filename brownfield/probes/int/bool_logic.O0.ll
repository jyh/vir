; ModuleID = 'bool_logic.c'
source_filename = "bool_logic.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @bool_logic(i32 noundef %x, i32 noundef %y) #0 !dbg !14 {
entry:
  %x.addr = alloca i32, align 4
  %y.addr = alloca i32, align 4
  %a = alloca i8, align 1
  %b = alloca i8, align 1
  %c = alloca i8, align 1
  %d = alloca i8, align 1
  store i32 %x, ptr %x.addr, align 4
    #dbg_declare(ptr %x.addr, !18, !DIExpression(), !19)
  store i32 %y, ptr %y.addr, align 4
    #dbg_declare(ptr %y.addr, !20, !DIExpression(), !21)
    #dbg_declare(ptr %a, !22, !DIExpression(), !24)
  %0 = load i32, ptr %x.addr, align 4, !dbg !25
  %1 = load i32, ptr %y.addr, align 4, !dbg !26
  %cmp = icmp slt i32 %0, %1, !dbg !27
  %storedv = zext i1 %cmp to i8, !dbg !24
  store i8 %storedv, ptr %a, align 1, !dbg !24
    #dbg_declare(ptr %b, !28, !DIExpression(), !29)
  %2 = load i32, ptr %x.addr, align 4, !dbg !30
  %cmp1 = icmp eq i32 %2, 7, !dbg !31
  %storedv2 = zext i1 %cmp1 to i8, !dbg !29
  store i8 %storedv2, ptr %b, align 1, !dbg !29
    #dbg_declare(ptr %c, !32, !DIExpression(), !33)
  %3 = load i8, ptr %a, align 1, !dbg !34
  %loadedv = trunc i8 %3 to i1, !dbg !34
  %conv = zext i1 %loadedv to i32, !dbg !34
  %4 = load i8, ptr %b, align 1, !dbg !35
  %loadedv3 = trunc i8 %4 to i1, !dbg !35
  %conv4 = zext i1 %loadedv3 to i32, !dbg !35
  %xor = xor i32 %conv, %conv4, !dbg !36
  %tobool = icmp ne i32 %xor, 0, !dbg !34
  %storedv5 = zext i1 %tobool to i8, !dbg !33
  store i8 %storedv5, ptr %c, align 1, !dbg !33
    #dbg_declare(ptr %d, !37, !DIExpression(), !38)
  %5 = load i8, ptr %b, align 1, !dbg !39
  %loadedv6 = trunc i8 %5 to i1, !dbg !39
  %lnot = xor i1 %loadedv6, true, !dbg !40
  %storedv7 = zext i1 %lnot to i8, !dbg !38
  store i8 %storedv7, ptr %d, align 1, !dbg !38
  %6 = load i8, ptr %a, align 1, !dbg !41
  %loadedv8 = trunc i8 %6 to i1, !dbg !41
  %conv9 = zext i1 %loadedv8 to i32, !dbg !42
  %7 = load i8, ptr %b, align 1, !dbg !43
  %loadedv10 = trunc i8 %7 to i1, !dbg !43
  %conv11 = zext i1 %loadedv10 to i32, !dbg !44
  %mul = mul nsw i32 2, %conv11, !dbg !45
  %add = add nsw i32 %conv9, %mul, !dbg !46
  %8 = load i8, ptr %c, align 1, !dbg !47
  %loadedv12 = trunc i8 %8 to i1, !dbg !47
  %conv13 = zext i1 %loadedv12 to i32, !dbg !48
  %mul14 = mul nsw i32 4, %conv13, !dbg !49
  %add15 = add nsw i32 %add, %mul14, !dbg !50
  %9 = load i8, ptr %d, align 1, !dbg !51
  %loadedv16 = trunc i8 %9 to i1, !dbg !51
  %conv17 = zext i1 %loadedv16 to i32, !dbg !52
  %mul18 = mul nsw i32 8, %conv17, !dbg !53
  %add19 = add nsw i32 %add15, %mul18, !dbg !54
  ret i32 %add19, !dbg !55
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
!8 = !DIFile(filename: "bool_logic.c", directory: ".", checksumkind: CSK_MD5, checksum: "c685e7794427a2d799f4bc27fac2a7dd")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !11, line: 30, baseType: !12)
!11 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!12 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "bool_logic", scope: !8, file: !8, line: 4, type: !15, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!15 = !DISubroutineType(types: !16)
!16 = !{!10, !10, !10}
!17 = !{}
!18 = !DILocalVariable(name: "x", arg: 1, scope: !14, file: !8, line: 4, type: !10)
!19 = !DILocation(line: 4, column: 28, scope: !14)
!20 = !DILocalVariable(name: "y", arg: 2, scope: !14, file: !8, line: 4, type: !10)
!21 = !DILocation(line: 4, column: 39, scope: !14)
!22 = !DILocalVariable(name: "a", scope: !14, file: !8, line: 5, type: !23)
!23 = !DIBasicType(name: "_Bool", size: 8, encoding: DW_ATE_boolean)
!24 = !DILocation(line: 5, column: 8, scope: !14)
!25 = !DILocation(line: 5, column: 12, scope: !14)
!26 = !DILocation(line: 5, column: 16, scope: !14)
!27 = !DILocation(line: 5, column: 14, scope: !14)
!28 = !DILocalVariable(name: "b", scope: !14, file: !8, line: 5, type: !23)
!29 = !DILocation(line: 5, column: 24, scope: !14)
!30 = !DILocation(line: 5, column: 28, scope: !14)
!31 = !DILocation(line: 5, column: 30, scope: !14)
!32 = !DILocalVariable(name: "c", scope: !14, file: !8, line: 6, type: !23)
!33 = !DILocation(line: 6, column: 8, scope: !14)
!34 = !DILocation(line: 6, column: 12, scope: !14)
!35 = !DILocation(line: 6, column: 16, scope: !14)
!36 = !DILocation(line: 6, column: 14, scope: !14)
!37 = !DILocalVariable(name: "d", scope: !14, file: !8, line: 6, type: !23)
!38 = !DILocation(line: 6, column: 24, scope: !14)
!39 = !DILocation(line: 6, column: 29, scope: !14)
!40 = !DILocation(line: 6, column: 28, scope: !14)
!41 = !DILocation(line: 7, column: 19, scope: !14)
!42 = !DILocation(line: 7, column: 10, scope: !14)
!43 = !DILocation(line: 7, column: 36, scope: !14)
!44 = !DILocation(line: 7, column: 27, scope: !14)
!45 = !DILocation(line: 7, column: 25, scope: !14)
!46 = !DILocation(line: 7, column: 21, scope: !14)
!47 = !DILocation(line: 7, column: 53, scope: !14)
!48 = !DILocation(line: 7, column: 44, scope: !14)
!49 = !DILocation(line: 7, column: 42, scope: !14)
!50 = !DILocation(line: 7, column: 38, scope: !14)
!51 = !DILocation(line: 7, column: 70, scope: !14)
!52 = !DILocation(line: 7, column: 61, scope: !14)
!53 = !DILocation(line: 7, column: 59, scope: !14)
!54 = !DILocation(line: 7, column: 55, scope: !14)
!55 = !DILocation(line: 7, column: 3, scope: !14)
