; ModuleID = 'plant_R1.c'
source_filename = "plant_R1.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @sum_copy(ptr noundef %src, i32 noundef %n) #0 !dbg !10 {
entry:
  %src.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %buf = alloca [16 x i8], align 1
  %s = alloca i32, align 4
  %i = alloca i32, align 4
  store ptr %src, ptr %src.addr, align 8
    #dbg_declare(ptr %src.addr, !22, !DIExpression(), !23)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !24, !DIExpression(), !25)
    #dbg_declare(ptr %buf, !26, !DIExpression(), !30)
  %0 = load i32, ptr %n.addr, align 4, !dbg !31
  %cmp = icmp sgt i32 %0, 16, !dbg !33
  br i1 %cmp, label %if.then, label %if.end, !dbg !33

if.then:                                          ; preds = %entry
  store i32 16, ptr %n.addr, align 4, !dbg !34
  br label %if.end, !dbg !35

if.end:                                           ; preds = %if.then, %entry
    #dbg_declare(ptr %s, !36, !DIExpression(), !37)
  store i32 0, ptr %s, align 4, !dbg !37
    #dbg_declare(ptr %i, !38, !DIExpression(), !40)
  store i32 0, ptr %i, align 4, !dbg !40
  br label %for.cond, !dbg !41

for.cond:                                         ; preds = %for.inc, %if.end
  %1 = load i32, ptr %i, align 4, !dbg !42
  %2 = load i32, ptr %n.addr, align 4, !dbg !44
  %cmp1 = icmp sle i32 %1, %2, !dbg !45
  br i1 %cmp1, label %for.body, label %for.end, !dbg !46

for.body:                                         ; preds = %for.cond
  %3 = load ptr, ptr %src.addr, align 8, !dbg !47
  %4 = load i32, ptr %i, align 4, !dbg !49
  %idxprom = sext i32 %4 to i64, !dbg !47
  %arrayidx = getelementptr inbounds i8, ptr %3, i64 %idxprom, !dbg !47
  %5 = load i8, ptr %arrayidx, align 1, !dbg !47
  %6 = load i32, ptr %i, align 4, !dbg !50
  %idxprom2 = sext i32 %6 to i64, !dbg !51
  %arrayidx3 = getelementptr inbounds [16 x i8], ptr %buf, i64 0, i64 %idxprom2, !dbg !51
  store i8 %5, ptr %arrayidx3, align 1, !dbg !52
  %7 = load i32, ptr %i, align 4, !dbg !53
  %idxprom4 = sext i32 %7 to i64, !dbg !54
  %arrayidx5 = getelementptr inbounds [16 x i8], ptr %buf, i64 0, i64 %idxprom4, !dbg !54
  %8 = load i8, ptr %arrayidx5, align 1, !dbg !54
  %conv = zext i8 %8 to i32, !dbg !54
  %9 = load i32, ptr %s, align 4, !dbg !55
  %add = add nsw i32 %9, %conv, !dbg !55
  store i32 %add, ptr %s, align 4, !dbg !55
  br label %for.inc, !dbg !56

for.inc:                                          ; preds = %for.body
  %10 = load i32, ptr %i, align 4, !dbg !57
  %inc = add nsw i32 %10, 1, !dbg !57
  store i32 %inc, ptr %i, align 4, !dbg !57
  br label %for.cond, !dbg !58, !llvm.loop !59

for.end:                                          ; preds = %for.cond
  %11 = load i32, ptr %s, align 4, !dbg !62
  ret i32 %11, !dbg !63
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
!8 = !DIFile(filename: "plant_R1.c", directory: ".", checksumkind: CSK_MD5, checksum: "013d4a7b781156fd1fdb8c8df5d0d588")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "sum_copy", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !21)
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
!21 = !{}
!22 = !DILocalVariable(name: "src", arg: 1, scope: !10, file: !8, line: 2, type: !16)
!23 = !DILocation(line: 2, column: 33, scope: !10)
!24 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 2, type: !13)
!25 = !DILocation(line: 2, column: 46, scope: !10)
!26 = !DILocalVariable(name: "buf", scope: !10, file: !8, line: 3, type: !27)
!27 = !DICompositeType(tag: DW_TAG_array_type, baseType: !18, size: 128, elements: !28)
!28 = !{!29}
!29 = !DISubrange(count: 16)
!30 = !DILocation(line: 3, column: 11, scope: !10)
!31 = !DILocation(line: 4, column: 7, scope: !32)
!32 = distinct !DILexicalBlock(scope: !10, file: !8, line: 4, column: 7)
!33 = !DILocation(line: 4, column: 9, scope: !32)
!34 = !DILocation(line: 4, column: 17, scope: !32)
!35 = !DILocation(line: 4, column: 15, scope: !32)
!36 = !DILocalVariable(name: "s", scope: !10, file: !8, line: 5, type: !13)
!37 = !DILocation(line: 5, column: 11, scope: !10)
!38 = !DILocalVariable(name: "i", scope: !39, file: !8, line: 6, type: !13)
!39 = distinct !DILexicalBlock(scope: !10, file: !8, line: 6, column: 3)
!40 = !DILocation(line: 6, column: 16, scope: !39)
!41 = !DILocation(line: 6, column: 8, scope: !39)
!42 = !DILocation(line: 6, column: 23, scope: !43)
!43 = distinct !DILexicalBlock(scope: !39, file: !8, line: 6, column: 3)
!44 = !DILocation(line: 6, column: 28, scope: !43)
!45 = !DILocation(line: 6, column: 25, scope: !43)
!46 = !DILocation(line: 6, column: 3, scope: !39)
!47 = !DILocation(line: 6, column: 47, scope: !48)
!48 = distinct !DILexicalBlock(scope: !43, file: !8, line: 6, column: 36)
!49 = !DILocation(line: 6, column: 51, scope: !48)
!50 = !DILocation(line: 6, column: 42, scope: !48)
!51 = !DILocation(line: 6, column: 38, scope: !48)
!52 = !DILocation(line: 6, column: 45, scope: !48)
!53 = !DILocation(line: 6, column: 64, scope: !48)
!54 = !DILocation(line: 6, column: 60, scope: !48)
!55 = !DILocation(line: 6, column: 57, scope: !48)
!56 = !DILocation(line: 6, column: 68, scope: !48)
!57 = !DILocation(line: 6, column: 32, scope: !43)
!58 = !DILocation(line: 6, column: 3, scope: !43)
!59 = distinct !{!59, !46, !60, !61}
!60 = !DILocation(line: 6, column: 68, scope: !39)
!61 = !{!"llvm.loop.mustprogress"}
!62 = !DILocation(line: 7, column: 10, scope: !10)
!63 = !DILocation(line: 7, column: 3, scope: !10)
