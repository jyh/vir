; ModuleID = 'it_walk.c'
source_filename = "it_walk.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @it_walk(ptr noundef %av) #0 !dbg !10 {
entry:
  %av.addr = alloca ptr, align 8
  %n = alloca i64, align 8
  %from = alloca ptr, align 8
  store ptr %av, ptr %av.addr, align 8
    #dbg_declare(ptr %av.addr, !18, !DIExpression(), !19)
    #dbg_declare(ptr %n, !20, !DIExpression(), !21)
  store i64 0, ptr %n, align 8, !dbg !21
    #dbg_declare(ptr %from, !22, !DIExpression(), !23)
  br label %for.cond, !dbg !24

for.cond:                                         ; preds = %for.inc, %entry
  %0 = load ptr, ptr %av.addr, align 8, !dbg !25
  %1 = load ptr, ptr %0, align 8, !dbg !28
  store ptr %1, ptr %from, align 8, !dbg !29
  %tobool = icmp ne ptr %1, null, !dbg !30
  br i1 %tobool, label %for.body, label %for.end, !dbg !30

for.body:                                         ; preds = %for.cond
  br label %while.cond, !dbg !31

while.cond:                                       ; preds = %while.body, %for.body
  %2 = load ptr, ptr %from, align 8, !dbg !32
  %3 = load i8, ptr %2, align 1, !dbg !33
  %tobool1 = icmp ne i8 %3, 0, !dbg !31
  br i1 %tobool1, label %while.body, label %while.end, !dbg !31

while.body:                                       ; preds = %while.cond
  %4 = load i64, ptr %n, align 8, !dbg !34
  %inc = add nsw i64 %4, 1, !dbg !34
  store i64 %inc, ptr %n, align 8, !dbg !34
  %5 = load ptr, ptr %from, align 8, !dbg !36
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %5, i32 1, !dbg !36
  store ptr %incdec.ptr, ptr %from, align 8, !dbg !36
  br label %while.cond, !dbg !31, !llvm.loop !37

while.end:                                        ; preds = %while.cond
  br label %for.inc, !dbg !31

for.inc:                                          ; preds = %while.end
  %6 = load ptr, ptr %av.addr, align 8, !dbg !40
  %incdec.ptr2 = getelementptr inbounds nuw ptr, ptr %6, i32 1, !dbg !40
  store ptr %incdec.ptr2, ptr %av.addr, align 8, !dbg !40
  br label %for.cond, !dbg !41, !llvm.loop !42

for.end:                                          ; preds = %for.cond
  %7 = load i64, ptr %n, align 8, !dbg !44
  ret i64 %7, !dbg !45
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
!8 = !DIFile(filename: "it_walk.c", directory: ".", checksumkind: CSK_MD5, checksum: "835d79cf58a34543c457f2bc7cc656c8")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "it_walk", scope: !8, file: !8, line: 4, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14}
!13 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!17 = !{}
!18 = !DILocalVariable(name: "av", arg: 1, scope: !10, file: !8, line: 4, type: !14)
!19 = !DILocation(line: 4, column: 21, scope: !10)
!20 = !DILocalVariable(name: "n", scope: !10, file: !8, line: 6, type: !13)
!21 = !DILocation(line: 6, column: 7, scope: !10)
!22 = !DILocalVariable(name: "from", scope: !10, file: !8, line: 7, type: !15)
!23 = !DILocation(line: 7, column: 8, scope: !10)
!24 = !DILocation(line: 9, column: 2, scope: !10)
!25 = !DILocation(line: 9, column: 18, scope: !26)
!26 = distinct !DILexicalBlock(scope: !27, file: !8, line: 9, column: 2)
!27 = distinct !DILexicalBlock(scope: !10, file: !8, line: 9, column: 2)
!28 = !DILocation(line: 9, column: 17, scope: !26)
!29 = !DILocation(line: 9, column: 15, scope: !26)
!30 = !DILocation(line: 9, column: 2, scope: !27)
!31 = !DILocation(line: 10, column: 3, scope: !26)
!32 = !DILocation(line: 10, column: 11, scope: !26)
!33 = !DILocation(line: 10, column: 10, scope: !26)
!34 = !DILocation(line: 11, column: 5, scope: !35)
!35 = distinct !DILexicalBlock(scope: !26, file: !8, line: 10, column: 17)
!36 = !DILocation(line: 12, column: 8, scope: !35)
!37 = distinct !{!37, !31, !38, !39}
!38 = !DILocation(line: 13, column: 3, scope: !26)
!39 = !{!"llvm.loop.mustprogress"}
!40 = !DILocation(line: 9, column: 25, scope: !26)
!41 = !DILocation(line: 9, column: 2, scope: !26)
!42 = distinct !{!42, !30, !43, !39}
!43 = !DILocation(line: 13, column: 3, scope: !27)
!44 = !DILocation(line: 14, column: 9, scope: !10)
!45 = !DILocation(line: 14, column: 2, scope: !10)
