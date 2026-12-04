; ModuleID = 'cares_count.c'
source_filename = "cares_count.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @cares_count(ptr noundef %name) #0 !dbg !10 {
entry:
  %name.addr = alloca ptr, align 8
  %len = alloca i32, align 4
  %p = alloca ptr, align 8
  store ptr %name, ptr %name.addr, align 8
    #dbg_declare(ptr %name.addr, !18, !DIExpression(), !19)
    #dbg_declare(ptr %len, !20, !DIExpression(), !21)
    #dbg_declare(ptr %p, !22, !DIExpression(), !23)
  store i32 1, ptr %len, align 4, !dbg !24
  %0 = load ptr, ptr %name.addr, align 8, !dbg !25
  store ptr %0, ptr %p, align 8, !dbg !27
  br label %for.cond, !dbg !28

for.cond:                                         ; preds = %for.inc, %entry
  %1 = load ptr, ptr %p, align 8, !dbg !29
  %2 = load i8, ptr %1, align 1, !dbg !31
  %tobool = icmp ne i8 %2, 0, !dbg !32
  br i1 %tobool, label %for.body, label %for.end, !dbg !32

for.body:                                         ; preds = %for.cond
  %3 = load ptr, ptr %p, align 8, !dbg !33
  %4 = load i8, ptr %3, align 1, !dbg !36
  %conv = sext i8 %4 to i32, !dbg !36
  %cmp = icmp eq i32 %conv, 92, !dbg !37
  br i1 %cmp, label %land.lhs.true, label %if.end, !dbg !38

land.lhs.true:                                    ; preds = %for.body
  %5 = load ptr, ptr %p, align 8, !dbg !39
  %add.ptr = getelementptr inbounds i8, ptr %5, i64 1, !dbg !40
  %6 = load i8, ptr %add.ptr, align 1, !dbg !41
  %conv2 = sext i8 %6 to i32, !dbg !41
  %cmp3 = icmp ne i32 %conv2, 0, !dbg !42
  br i1 %cmp3, label %if.then, label %if.end, !dbg !38

if.then:                                          ; preds = %land.lhs.true
  %7 = load ptr, ptr %p, align 8, !dbg !43
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %7, i32 1, !dbg !43
  store ptr %incdec.ptr, ptr %p, align 8, !dbg !43
  br label %if.end, !dbg !44

if.end:                                           ; preds = %if.then, %land.lhs.true, %for.body
  %8 = load i32, ptr %len, align 4, !dbg !45
  %inc = add nsw i32 %8, 1, !dbg !45
  store i32 %inc, ptr %len, align 4, !dbg !45
  br label %for.inc, !dbg !46

for.inc:                                          ; preds = %if.end
  %9 = load ptr, ptr %p, align 8, !dbg !47
  %incdec.ptr5 = getelementptr inbounds nuw i8, ptr %9, i32 1, !dbg !47
  store ptr %incdec.ptr5, ptr %p, align 8, !dbg !47
  br label %for.cond, !dbg !48, !llvm.loop !49

for.end:                                          ; preds = %for.cond
  %10 = load ptr, ptr %name.addr, align 8, !dbg !52
  %11 = load i8, ptr %10, align 1, !dbg !54
  %conv6 = sext i8 %11 to i32, !dbg !54
  %tobool7 = icmp ne i32 %conv6, 0, !dbg !54
  br i1 %tobool7, label %land.lhs.true8, label %if.end15, !dbg !55

land.lhs.true8:                                   ; preds = %for.end
  %12 = load ptr, ptr %p, align 8, !dbg !56
  %add.ptr9 = getelementptr inbounds i8, ptr %12, i64 -1, !dbg !57
  %13 = load i8, ptr %add.ptr9, align 1, !dbg !58
  %conv10 = sext i8 %13 to i32, !dbg !58
  %cmp11 = icmp ne i32 %conv10, 46, !dbg !59
  br i1 %cmp11, label %if.then13, label %if.end15, !dbg !55

if.then13:                                        ; preds = %land.lhs.true8
  %14 = load i32, ptr %len, align 4, !dbg !60
  %inc14 = add nsw i32 %14, 1, !dbg !60
  store i32 %inc14, ptr %len, align 4, !dbg !60
  br label %if.end15, !dbg !61

if.end15:                                         ; preds = %if.then13, %land.lhs.true8, %for.end
  %15 = load i32, ptr %len, align 4, !dbg !62
  ret i32 %15, !dbg !63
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
!8 = !DIFile(filename: "cares_count.c", directory: ".", checksumkind: CSK_MD5, checksum: "80595f9fac23acff38428ddf2427ce71")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "cares_count", scope: !8, file: !8, line: 20, type: !11, scopeLine: 21, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !16)
!16 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!17 = !{}
!18 = !DILocalVariable(name: "name", arg: 1, scope: !10, file: !8, line: 20, type: !14)
!19 = !DILocation(line: 20, column: 25, scope: !10)
!20 = !DILocalVariable(name: "len", scope: !10, file: !8, line: 22, type: !13)
!21 = !DILocation(line: 22, column: 7, scope: !10)
!22 = !DILocalVariable(name: "p", scope: !10, file: !8, line: 23, type: !14)
!23 = !DILocation(line: 23, column: 15, scope: !10)
!24 = !DILocation(line: 25, column: 7, scope: !10)
!25 = !DILocation(line: 26, column: 12, scope: !26)
!26 = distinct !DILexicalBlock(scope: !10, file: !8, line: 26, column: 3)
!27 = !DILocation(line: 26, column: 10, scope: !26)
!28 = !DILocation(line: 26, column: 8, scope: !26)
!29 = !DILocation(line: 26, column: 19, scope: !30)
!30 = distinct !DILexicalBlock(scope: !26, file: !8, line: 26, column: 3)
!31 = !DILocation(line: 26, column: 18, scope: !30)
!32 = !DILocation(line: 26, column: 3, scope: !26)
!33 = !DILocation(line: 28, column: 12, scope: !34)
!34 = distinct !DILexicalBlock(scope: !35, file: !8, line: 28, column: 11)
!35 = distinct !DILexicalBlock(scope: !30, file: !8, line: 27, column: 5)
!36 = !DILocation(line: 28, column: 11, scope: !34)
!37 = !DILocation(line: 28, column: 14, scope: !34)
!38 = !DILocation(line: 28, column: 22, scope: !34)
!39 = !DILocation(line: 28, column: 27, scope: !34)
!40 = !DILocation(line: 28, column: 29, scope: !34)
!41 = !DILocation(line: 28, column: 25, scope: !34)
!42 = !DILocation(line: 28, column: 34, scope: !34)
!43 = !DILocation(line: 29, column: 10, scope: !34)
!44 = !DILocation(line: 29, column: 9, scope: !34)
!45 = !DILocation(line: 30, column: 10, scope: !35)
!46 = !DILocation(line: 31, column: 5, scope: !35)
!47 = !DILocation(line: 26, column: 23, scope: !30)
!48 = !DILocation(line: 26, column: 3, scope: !30)
!49 = distinct !{!49, !32, !50, !51}
!50 = !DILocation(line: 31, column: 5, scope: !26)
!51 = !{!"llvm.loop.mustprogress"}
!52 = !DILocation(line: 36, column: 8, scope: !53)
!53 = distinct !DILexicalBlock(scope: !10, file: !8, line: 36, column: 7)
!54 = !DILocation(line: 36, column: 7, scope: !53)
!55 = !DILocation(line: 36, column: 13, scope: !53)
!56 = !DILocation(line: 36, column: 18, scope: !53)
!57 = !DILocation(line: 36, column: 20, scope: !53)
!58 = !DILocation(line: 36, column: 16, scope: !53)
!59 = !DILocation(line: 36, column: 25, scope: !53)
!60 = !DILocation(line: 37, column: 8, scope: !53)
!61 = !DILocation(line: 37, column: 5, scope: !53)
!62 = !DILocation(line: 38, column: 10, scope: !10)
!63 = !DILocation(line: 38, column: 3, scope: !10)
