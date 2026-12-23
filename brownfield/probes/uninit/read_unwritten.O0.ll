; ModuleID = 'read_unwritten.c'
source_filename = "read_unwritten.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @read_unwritten(i32 noundef %n) #0 !dbg !10 {
entry:
  %n.addr = alloca i32, align 4
  %buf = alloca [16 x i8], align 1
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !17, !DIExpression(), !18)
    #dbg_declare(ptr %buf, !19, !DIExpression(), !26)
  %arrayidx = getelementptr inbounds [16 x i8], ptr %buf, i64 0, i64 0, !dbg !27
  store i8 1, ptr %arrayidx, align 1, !dbg !28
  %arrayidx1 = getelementptr inbounds [16 x i8], ptr %buf, i64 0, i64 1, !dbg !29
  %0 = load i8, ptr %arrayidx1, align 1, !dbg !29
  %conv = zext i8 %0 to i32, !dbg !29
  ret i32 %conv, !dbg !30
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
!8 = !DIFile(filename: "read_unwritten.c", directory: ".", checksumkind: CSK_MD5, checksum: "c835a1afa3fc89eeba6ca6cd807fa8b5")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "read_unwritten", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !16)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !14, line: 30, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !{}
!17 = !DILocalVariable(name: "n", arg: 1, scope: !10, file: !8, line: 2, type: !13)
!18 = !DILocation(line: 2, column: 32, scope: !10)
!19 = !DILocalVariable(name: "buf", scope: !10, file: !8, line: 2, type: !20)
!20 = !DICompositeType(tag: DW_TAG_array_type, baseType: !21, size: 128, elements: !24)
!21 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !22, line: 31, baseType: !23)
!22 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!23 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!24 = !{!25}
!25 = !DISubrange(count: 16)
!26 = !DILocation(line: 2, column: 45, scope: !10)
!27 = !DILocation(line: 2, column: 54, scope: !10)
!28 = !DILocation(line: 2, column: 61, scope: !10)
!29 = !DILocation(line: 2, column: 73, scope: !10)
!30 = !DILocation(line: 2, column: 66, scope: !10)
