; ModuleID = 'c5_wide.c'
source_filename = "c5_wide.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @c5_wide(ptr noundef %p, i32 noundef %n) #0 !dbg !10 {
entry:
  %p.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %q = alloca ptr, align 8
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !22, !DIExpression(), !23)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !24, !DIExpression(), !25)
    #dbg_declare(ptr %q, !26, !DIExpression(), !27)
  %0 = load ptr, ptr %p.addr, align 8, !dbg !28
  store ptr %0, ptr %q, align 8, !dbg !27
  br label %while.cond, !dbg !29

while.cond:                                       ; preds = %while.body, %entry
  %1 = load i32, ptr %n.addr, align 4, !dbg !30
  %cmp = icmp sgt i32 %1, 0, !dbg !31
  br i1 %cmp, label %while.body, label %while.end, !dbg !29

while.body:                                       ; preds = %while.cond
  %2 = load ptr, ptr %p.addr, align 8, !dbg !32
  %incdec.ptr = getelementptr inbounds nuw i32, ptr %2, i32 1, !dbg !32
  store ptr %incdec.ptr, ptr %p.addr, align 8, !dbg !32
  %3 = load i32, ptr %n.addr, align 4, !dbg !34
  %dec = add nsw i32 %3, -1, !dbg !34
  store i32 %dec, ptr %n.addr, align 4, !dbg !34
  br label %while.cond, !dbg !29, !llvm.loop !35

while.end:                                        ; preds = %while.cond
  %4 = load ptr, ptr %p.addr, align 8, !dbg !38
  %5 = load ptr, ptr %q, align 8, !dbg !39
  %sub.ptr.lhs.cast = ptrtoint ptr %4 to i64, !dbg !40
  %sub.ptr.rhs.cast = ptrtoint ptr %5 to i64, !dbg !40
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !40
  %sub.ptr.div = sdiv exact i64 %sub.ptr.sub, 4, !dbg !40
  ret i64 %sub.ptr.div, !dbg !41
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
!8 = !DIFile(filename: "c5_wide.c", directory: ".", checksumkind: CSK_MD5, checksum: "757ffbaadd866098d1f80c9e349afb60")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "c5_wide", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !21)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !16, !18}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "int64_t", file: !14, line: 30, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int64_t.h", directory: "", checksumkind: CSK_MD5, checksum: "e6d85c1a9e23dbf7518ce3b162aac800")
!15 = !DIBasicType(name: "long long", size: 64, encoding: DW_ATE_signed)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !18)
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !19, line: 30, baseType: !20)
!19 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!20 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!21 = !{}
!22 = !DILocalVariable(name: "p", arg: 1, scope: !10, file: !8, line: 2, type: !16)
!23 = !DILocation(line: 2, column: 32, scope: !10)
!24 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 2, type: !18)
!25 = !DILocation(line: 2, column: 43, scope: !10)
!26 = !DILocalVariable(name: "q", scope: !10, file: !8, line: 2, type: !16)
!27 = !DILocation(line: 2, column: 63, scope: !10)
!28 = !DILocation(line: 2, column: 67, scope: !10)
!29 = !DILocation(line: 2, column: 70, scope: !10)
!30 = !DILocation(line: 2, column: 77, scope: !10)
!31 = !DILocation(line: 2, column: 79, scope: !10)
!32 = !DILocation(line: 2, column: 87, scope: !33)
!33 = distinct !DILexicalBlock(scope: !10, file: !8, line: 2, column: 84)
!34 = !DILocation(line: 2, column: 92, scope: !33)
!35 = distinct !{!35, !29, !36, !37}
!36 = !DILocation(line: 2, column: 96, scope: !10)
!37 = !{!"llvm.loop.mustprogress"}
!38 = !DILocation(line: 2, column: 105, scope: !10)
!39 = !DILocation(line: 2, column: 109, scope: !10)
!40 = !DILocation(line: 2, column: 107, scope: !10)
!41 = !DILocation(line: 2, column: 98, scope: !10)
