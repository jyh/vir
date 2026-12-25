; ModuleID = 'plant_R1.c'
source_filename = "plant_R1.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: nofree norecurse nosync nounwind ssp memory(argmem: read) uwtable(sync)
define i32 @sum_copy(ptr noundef readonly captures(none) %src, i32 noundef %n) local_unnamed_addr #0 !dbg !10 {
entry:
    #dbg_value(ptr %src, !22, !DIExpression(), !31)
    #dbg_value(i32 %n, !23, !DIExpression(), !31)
    #dbg_value(i32 poison, !23, !DIExpression(), !31)
    #dbg_value(i32 0, !28, !DIExpression(), !31)
    #dbg_value(i32 0, !29, !DIExpression(), !32)
  %cmp1.not12 = icmp slt i32 %n, 0, !dbg !33
  br i1 %cmp1.not12, label %for.cond.cleanup, label %for.body.preheader, !dbg !35

for.body.preheader:                               ; preds = %entry
  %spec.store.select = tail call i32 @llvm.smin.i32(i32 %n, i32 16), !dbg !36
    #dbg_value(i32 %spec.store.select, !23, !DIExpression(), !31)
  %0 = add nuw nsw i32 %spec.store.select, 1, !dbg !35
  %wide.trip.count = zext nneg i32 %0 to i64, !dbg !33
  br label %for.body, !dbg !35

for.cond.cleanup:                                 ; preds = %for.body, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add, %for.body ], !dbg !31
  ret i32 %s.0.lcssa, !dbg !38

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %s.013 = phi i32 [ 0, %for.body.preheader ], [ %add, %for.body ]
    #dbg_value(i64 %indvars.iv, !29, !DIExpression(), !32)
    #dbg_value(i32 %s.013, !28, !DIExpression(), !31)
  %arrayidx = getelementptr inbounds nuw i8, ptr %src, i64 %indvars.iv, !dbg !39
  %1 = load i8, ptr %arrayidx, align 1, !dbg !39, !tbaa !41
    #dbg_value(i8 poison, !24, !DIExpression(), !31)
  %conv = zext i8 %1 to i32, !dbg !44
  %add = add nuw nsw i32 %s.013, %conv, !dbg !45
    #dbg_value(i32 %add, !28, !DIExpression(), !31)
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1, !dbg !46
    #dbg_value(i64 %indvars.iv.next, !29, !DIExpression(), !32)
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count, !dbg !33
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !dbg !35, !llvm.loop !47
}

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smin.i32(i32, i32) #1

attributes #0 = { nofree norecurse nosync nounwind ssp memory(argmem: read) uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }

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
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "plant_R1.c", directory: ".", checksumkind: CSK_MD5, checksum: "013d4a7b781156fd1fdb8c8df5d0d588")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "sum_copy", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped | DIFlagAllCallsDescribed, spFlags: DISPFlagDefinition | DISPFlagOptimized, unit: !7, retainedNodes: !21)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !16, !13}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !14, line: 30, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !18)
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !19, line: 31, baseType: !20)
!19 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!20 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!21 = !{!22, !23, !24, !28, !29}
!22 = !DILocalVariable(name: "src", arg: 1, scope: !10, file: !8, line: 2, type: !16)
!23 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 2, type: !13)
!24 = !DILocalVariable(name: "buf", scope: !10, file: !8, line: 3, type: !25)
!25 = !DICompositeType(tag: DW_TAG_array_type, baseType: !18, size: 128, elements: !26)
!26 = !{!27}
!27 = !DISubrange(count: 16)
!28 = !DILocalVariable(name: "s", scope: !10, file: !8, line: 5, type: !13)
!29 = !DILocalVariable(name: "i", scope: !30, file: !8, line: 6, type: !13)
!30 = distinct !DILexicalBlock(scope: !10, file: !8, line: 6, column: 3)
!31 = !DILocation(line: 0, scope: !10)
!32 = !DILocation(line: 0, scope: !30)
!33 = !DILocation(line: 6, column: 25, scope: !34)
!34 = distinct !DILexicalBlock(scope: !30, file: !8, line: 6, column: 3)
!35 = !DILocation(line: 6, column: 3, scope: !30)
!36 = !DILocation(line: 4, column: 9, scope: !37)
!37 = distinct !DILexicalBlock(scope: !10, file: !8, line: 4, column: 7)
!38 = !DILocation(line: 7, column: 3, scope: !10)
!39 = !DILocation(line: 6, column: 47, scope: !40)
!40 = distinct !DILexicalBlock(scope: !34, file: !8, line: 6, column: 36)
!41 = !{!42, !42, i64 0}
!42 = !{!"omnipotent char", !43, i64 0}
!43 = !{!"Simple C/C++ TBAA"}
!44 = !DILocation(line: 6, column: 60, scope: !40)
!45 = !DILocation(line: 6, column: 57, scope: !40)
!46 = !DILocation(line: 6, column: 32, scope: !34)
!47 = distinct !{!47, !35, !48, !49, !50}
!48 = !DILocation(line: 6, column: 68, scope: !30)
!49 = !{!"llvm.loop.mustprogress"}
!50 = !{!"llvm.loop.unroll.disable"}
