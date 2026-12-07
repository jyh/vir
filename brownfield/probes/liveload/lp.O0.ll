; ModuleID = 'lp.c'
source_filename = "lp.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @lp(ptr noundef %b, i32 noundef %s) #0 !dbg !10 {
entry:
  %b.addr = alloca ptr, align 8
  %s.addr = alloca i32, align 4
  %p = alloca ptr, align 8
  store ptr %b, ptr %b.addr, align 8
    #dbg_declare(ptr %b.addr, !18, !DIExpression(), !19)
  store i32 %s, ptr %s.addr, align 4
    #dbg_declare(ptr %s.addr, !20, !DIExpression(), !21)
    #dbg_declare(ptr %p, !22, !DIExpression(), !23)
  %0 = load ptr, ptr %b.addr, align 8, !dbg !24
  store ptr %0, ptr %p, align 8, !dbg !23
  %1 = load ptr, ptr %p, align 8, !dbg !25
  %add.ptr = getelementptr inbounds i8, ptr %1, i64 1, !dbg !26
  store ptr %add.ptr, ptr %p, align 8, !dbg !27
  %2 = load ptr, ptr %p, align 8, !dbg !28
  %3 = load i32, ptr %s.addr, align 4, !dbg !29
  %cmp = icmp sgt i32 %3, 2, !dbg !30
  br i1 %cmp, label %cond.true, label %cond.false, !dbg !29

cond.true:                                        ; preds = %entry
  br label %cond.end, !dbg !29

cond.false:                                       ; preds = %entry
  %4 = load i32, ptr %s.addr, align 4, !dbg !31
  br label %cond.end, !dbg !29

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ 2, %cond.true ], [ %4, %cond.false ], !dbg !29
  %idx.ext = sext i32 %cond to i64, !dbg !32
  %add.ptr1 = getelementptr inbounds i8, ptr %2, i64 %idx.ext, !dbg !32
  %5 = load i8, ptr %add.ptr1, align 1, !dbg !33
  %conv = zext i8 %5 to i32, !dbg !33
  ret i32 %conv, !dbg !34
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
!8 = !DIFile(filename: "lp.c", directory: ".", checksumkind: CSK_MD5, checksum: "7a6d10e12ab2bb1b2842e66514982457")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "lp", scope: !8, file: !8, line: 4, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !16)
!16 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!17 = !{}
!18 = !DILocalVariable(name: "b", arg: 1, scope: !10, file: !8, line: 4, type: !14)
!19 = !DILocation(line: 4, column: 29, scope: !10)
!20 = !DILocalVariable(name: "s", arg: 2, scope: !10, file: !8, line: 4, type: !13)
!21 = !DILocation(line: 4, column: 36, scope: !10)
!22 = !DILocalVariable(name: "p", scope: !10, file: !8, line: 6, type: !14)
!23 = !DILocation(line: 6, column: 23, scope: !10)
!24 = !DILocation(line: 6, column: 27, scope: !10)
!25 = !DILocation(line: 7, column: 6, scope: !10)
!26 = !DILocation(line: 7, column: 8, scope: !10)
!27 = !DILocation(line: 7, column: 4, scope: !10)
!28 = !DILocation(line: 8, column: 11, scope: !10)
!29 = !DILocation(line: 8, column: 16, scope: !10)
!30 = !DILocation(line: 8, column: 18, scope: !10)
!31 = !DILocation(line: 8, column: 28, scope: !10)
!32 = !DILocation(line: 8, column: 13, scope: !10)
!33 = !DILocation(line: 8, column: 9, scope: !10)
!34 = !DILocation(line: 8, column: 2, scope: !10)
