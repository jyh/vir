; ModuleID = 'ip.c'
source_filename = "ip.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @ip(i32 noundef %s, i32 noundef %t) #0 !dbg !10 {
entry:
  %s.addr = alloca i32, align 4
  %t.addr = alloca i32, align 4
  %d = alloca i32, align 4
  %e = alloca i32, align 4
  %i = alloca i32, align 4
  %a = alloca i32, align 4
  store i32 %s, ptr %s.addr, align 4
    #dbg_declare(ptr %s.addr, !15, !DIExpression(), !16)
  store i32 %t, ptr %t.addr, align 4
    #dbg_declare(ptr %t.addr, !17, !DIExpression(), !18)
    #dbg_declare(ptr %d, !19, !DIExpression(), !20)
  %0 = load i32, ptr %s.addr, align 4, !dbg !21
  %cmp = icmp sgt i32 %0, 254, !dbg !22
  br i1 %cmp, label %cond.true, label %cond.false, !dbg !21

cond.true:                                        ; preds = %entry
  br label %cond.end, !dbg !21

cond.false:                                       ; preds = %entry
  %1 = load i32, ptr %s.addr, align 4, !dbg !23
  br label %cond.end, !dbg !21

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ 254, %cond.true ], [ %1, %cond.false ], !dbg !21
  store i32 %cond, ptr %d, align 4, !dbg !20
    #dbg_declare(ptr %e, !24, !DIExpression(), !25)
  %2 = load i32, ptr %t.addr, align 4, !dbg !26
  %cmp1 = icmp slt i32 %2, 0, !dbg !27
  br i1 %cmp1, label %cond.true2, label %cond.false3, !dbg !26

cond.true2:                                       ; preds = %cond.end
  %3 = load i32, ptr %t.addr, align 4, !dbg !28
  %sub = sub nsw i32 0, %3, !dbg !29
  br label %cond.end4, !dbg !26

cond.false3:                                      ; preds = %cond.end
  %4 = load i32, ptr %t.addr, align 4, !dbg !30
  %5 = load i32, ptr %d, align 4, !dbg !31
  %add = add nsw i32 %4, %5, !dbg !32
  br label %cond.end4, !dbg !26

cond.end4:                                        ; preds = %cond.false3, %cond.true2
  %cond5 = phi i32 [ %sub, %cond.true2 ], [ %add, %cond.false3 ], !dbg !26
  store i32 %cond5, ptr %e, align 4, !dbg !25
    #dbg_declare(ptr %i, !33, !DIExpression(), !34)
    #dbg_declare(ptr %a, !35, !DIExpression(), !36)
  store i32 0, ptr %a, align 4, !dbg !36
  store i32 0, ptr %i, align 4, !dbg !37
  br label %for.cond, !dbg !39

for.cond:                                         ; preds = %for.inc, %cond.end4
  %6 = load i32, ptr %i, align 4, !dbg !40
  %cmp6 = icmp slt i32 %6, 3, !dbg !42
  br i1 %cmp6, label %for.body, label %for.end, !dbg !43

for.body:                                         ; preds = %for.cond
  %7 = load i32, ptr %a, align 4, !dbg !44
  %8 = load i32, ptr %i, align 4, !dbg !45
  %cmp7 = icmp eq i32 %8, 1, !dbg !46
  br i1 %cmp7, label %cond.true8, label %cond.false9, !dbg !45

cond.true8:                                       ; preds = %for.body
  %9 = load i32, ptr %e, align 4, !dbg !47
  store i32 7, ptr %a, align 4
  br label %cond.end10, !dbg !45

cond.false9:                                      ; preds = %for.body
  %10 = load i32, ptr %d, align 4, !dbg !48
  br label %cond.end10, !dbg !45

cond.end10:                                       ; preds = %cond.false9, %cond.true8
  %cond11 = phi i32 [ %9, %cond.true8 ], [ %10, %cond.false9 ], !dbg !45
  %add12 = add nsw i32 %7, %cond11, !dbg !49
  store i32 %add12, ptr %a, align 4, !dbg !50
  br label %for.inc, !dbg !51

for.inc:                                          ; preds = %cond.end10
  %11 = load i32, ptr %i, align 4, !dbg !52
  %inc = add nsw i32 %11, 1, !dbg !52
  store i32 %inc, ptr %i, align 4, !dbg !52
  br label %for.cond, !dbg !53, !llvm.loop !54

for.end:                                          ; preds = %for.cond
  %12 = load i32, ptr %a, align 4, !dbg !57
  ret i32 %12, !dbg !58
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
!8 = !DIFile(filename: "ip.c", directory: ".", checksumkind: CSK_MD5, checksum: "0f7f3cc8c924520ef639e5c29b69372b")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "ip", scope: !8, file: !8, line: 3, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "s", arg: 1, scope: !10, file: !8, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 12, scope: !10)
!17 = !DILocalVariable(name: "t", arg: 2, scope: !10, file: !8, line: 3, type: !13)
!18 = !DILocation(line: 3, column: 19, scope: !10)
!19 = !DILocalVariable(name: "d", scope: !10, file: !8, line: 5, type: !13)
!20 = !DILocation(line: 5, column: 6, scope: !10)
!21 = !DILocation(line: 5, column: 10, scope: !10)
!22 = !DILocation(line: 5, column: 12, scope: !10)
!23 = !DILocation(line: 5, column: 26, scope: !10)
!24 = !DILocalVariable(name: "e", scope: !10, file: !8, line: 6, type: !13)
!25 = !DILocation(line: 6, column: 6, scope: !10)
!26 = !DILocation(line: 6, column: 10, scope: !10)
!27 = !DILocation(line: 6, column: 12, scope: !10)
!28 = !DILocation(line: 6, column: 19, scope: !10)
!29 = !DILocation(line: 6, column: 18, scope: !10)
!30 = !DILocation(line: 6, column: 23, scope: !10)
!31 = !DILocation(line: 6, column: 27, scope: !10)
!32 = !DILocation(line: 6, column: 25, scope: !10)
!33 = !DILocalVariable(name: "i", scope: !10, file: !8, line: 7, type: !13)
!34 = !DILocation(line: 7, column: 6, scope: !10)
!35 = !DILocalVariable(name: "a", scope: !10, file: !8, line: 7, type: !13)
!36 = !DILocation(line: 7, column: 9, scope: !10)
!37 = !DILocation(line: 8, column: 9, scope: !38)
!38 = distinct !DILexicalBlock(scope: !10, file: !8, line: 8, column: 2)
!39 = !DILocation(line: 8, column: 7, scope: !38)
!40 = !DILocation(line: 8, column: 14, scope: !41)
!41 = distinct !DILexicalBlock(scope: !38, file: !8, line: 8, column: 2)
!42 = !DILocation(line: 8, column: 16, scope: !41)
!43 = !DILocation(line: 8, column: 2, scope: !38)
!44 = !DILocation(line: 9, column: 7, scope: !41)
!45 = !DILocation(line: 9, column: 12, scope: !41)
!46 = !DILocation(line: 9, column: 14, scope: !41)
!47 = !DILocation(line: 9, column: 21, scope: !41)
!48 = !DILocation(line: 9, column: 25, scope: !41)
!49 = !DILocation(line: 9, column: 9, scope: !41)
!50 = !DILocation(line: 9, column: 5, scope: !41)
!51 = !DILocation(line: 9, column: 3, scope: !41)
!52 = !DILocation(line: 8, column: 22, scope: !41)
!53 = !DILocation(line: 8, column: 2, scope: !41)
!54 = distinct !{!54, !43, !55, !56}
!55 = !DILocation(line: 9, column: 26, scope: !38)
!56 = !{!"llvm.loop.mustprogress"}
!57 = !DILocation(line: 10, column: 9, scope: !10)
!58 = !DILocation(line: 10, column: 2, scope: !10)
