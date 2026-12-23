; ModuleID = 'trunc8.c'
source_filename = "trunc8.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @trunc8(i32 noundef %a) #0 !dbg !14 {
entry:
  %a.addr = alloca i32, align 4
  %b = alloca i8, align 1
  store i32 %a, ptr %a.addr, align 4
    #dbg_declare(ptr %a.addr, !21, !DIExpression(), !22)
    #dbg_declare(ptr %b, !23, !DIExpression(), !24)
  %0 = load i32, ptr %a.addr, align 4, !dbg !25
  %conv = trunc i32 %0 to i8, !dbg !26
  store i8 %conv, ptr %b, align 1, !dbg !24
  %1 = load i8, ptr %b, align 1, !dbg !27
  %conv1 = zext i8 %1 to i32, !dbg !27
  %add = add nsw i32 %conv1, 1, !dbg !28
  ret i32 %add, !dbg !29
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
!8 = !DIFile(filename: "trunc8.c", directory: ".", checksumkind: CSK_MD5, checksum: "1be043e221ec88a724c82697d0f469ad")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !11, line: 31, baseType: !12)
!11 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!12 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "trunc8", scope: !8, file: !8, line: 3, type: !15, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!15 = !DISubroutineType(types: !16)
!16 = !{!17, !17}
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !18, line: 30, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !{}
!21 = !DILocalVariable(name: "a", arg: 1, scope: !14, file: !8, line: 3, type: !17)
!22 = !DILocation(line: 3, column: 24, scope: !14)
!23 = !DILocalVariable(name: "b", scope: !14, file: !8, line: 3, type: !10)
!24 = !DILocation(line: 3, column: 37, scope: !14)
!25 = !DILocation(line: 3, column: 50, scope: !14)
!26 = !DILocation(line: 3, column: 41, scope: !14)
!27 = !DILocation(line: 3, column: 60, scope: !14)
!28 = !DILocation(line: 3, column: 62, scope: !14)
!29 = !DILocation(line: 3, column: 53, scope: !14)
