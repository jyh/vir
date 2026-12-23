; ModuleID = 'zext_bool.c'
source_filename = "zext_bool.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @zext_bool(i32 noundef %x, i32 noundef %y) #0 !dbg !10 {
entry:
  %x.addr = alloca i32, align 4
  %y.addr = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 %x, ptr %x.addr, align 4
    #dbg_declare(ptr %x.addr, !17, !DIExpression(), !18)
  store i32 %y, ptr %y.addr, align 4
    #dbg_declare(ptr %y.addr, !19, !DIExpression(), !20)
    #dbg_declare(ptr %b, !21, !DIExpression(), !22)
  %0 = load i32, ptr %x.addr, align 4, !dbg !23
  %1 = load i32, ptr %y.addr, align 4, !dbg !24
  %cmp = icmp slt i32 %0, %1, !dbg !25
  %conv = zext i1 %cmp to i32, !dbg !25
  store i32 %conv, ptr %b, align 4, !dbg !22
  %2 = load i32, ptr %b, align 4, !dbg !26
  %add = add nsw i32 %2, 1, !dbg !27
  ret i32 %add, !dbg !28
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
!8 = !DIFile(filename: "zext_bool.c", directory: ".", checksumkind: CSK_MD5, checksum: "2b218d6d82b04245ae125ad822880af5")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "zext_bool", scope: !8, file: !8, line: 3, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !16)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !13}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !14, line: 30, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !{}
!17 = !DILocalVariable(name: "x", arg: 1, scope: !10, file: !8, line: 3, type: !13)
!18 = !DILocation(line: 3, column: 27, scope: !10)
!19 = !DILocalVariable(name: "y", arg: 2, scope: !10, file: !8, line: 3, type: !13)
!20 = !DILocation(line: 3, column: 38, scope: !10)
!21 = !DILocalVariable(name: "b", scope: !10, file: !8, line: 3, type: !13)
!22 = !DILocation(line: 3, column: 51, scope: !10)
!23 = !DILocation(line: 3, column: 56, scope: !10)
!24 = !DILocation(line: 3, column: 60, scope: !10)
!25 = !DILocation(line: 3, column: 58, scope: !10)
!26 = !DILocation(line: 3, column: 71, scope: !10)
!27 = !DILocation(line: 3, column: 73, scope: !10)
!28 = !DILocation(line: 3, column: 64, scope: !10)
