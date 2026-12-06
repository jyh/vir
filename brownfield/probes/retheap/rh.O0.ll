; ModuleID = 'rh.c'
source_filename = "rh.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @rh(i64 noundef %n, i32 noundef %k) #0 !dbg !13 {
entry:
  %retval = alloca ptr, align 8
  %n.addr = alloca i64, align 8
  %k.addr = alloca i32, align 4
  %b = alloca ptr, align 8
  %i = alloca i64, align 8
  store i64 %n, ptr %n.addr, align 8
    #dbg_declare(ptr %n.addr, !20, !DIExpression(), !21)
  store i32 %k, ptr %k.addr, align 4
    #dbg_declare(ptr %k.addr, !22, !DIExpression(), !23)
    #dbg_declare(ptr %b, !24, !DIExpression(), !25)
    #dbg_declare(ptr %i, !26, !DIExpression(), !27)
  %0 = load i64, ptr %n.addr, align 8, !dbg !28
  %cmp = icmp sle i64 %0, 0, !dbg !30
  br i1 %cmp, label %if.then, label %lor.lhs.false, !dbg !31

lor.lhs.false:                                    ; preds = %entry
  %1 = load i64, ptr %n.addr, align 8, !dbg !32
  %call = call ptr @malloc(i64 noundef %1) #2, !dbg !33
  store ptr %call, ptr %b, align 8, !dbg !34
  %cmp1 = icmp eq ptr %call, null, !dbg !35
  br i1 %cmp1, label %if.then, label %if.end, !dbg !31

if.then:                                          ; preds = %lor.lhs.false, %entry
  store ptr null, ptr %retval, align 8, !dbg !36
  br label %return, !dbg !36

if.end:                                           ; preds = %lor.lhs.false
  store i64 0, ptr %i, align 8, !dbg !37
  br label %for.cond, !dbg !39

for.cond:                                         ; preds = %for.inc, %if.end
  %2 = load i64, ptr %i, align 8, !dbg !40
  %3 = load i64, ptr %n.addr, align 8, !dbg !42
  %cmp2 = icmp slt i64 %2, %3, !dbg !43
  br i1 %cmp2, label %for.body, label %for.end, !dbg !44

for.body:                                         ; preds = %for.cond
  %4 = load i64, ptr %i, align 8, !dbg !45
  %add = add nsw i64 %4, 10, !dbg !46
  %conv = trunc i64 %add to i8, !dbg !47
  %5 = load ptr, ptr %b, align 8, !dbg !48
  %6 = load i64, ptr %i, align 8, !dbg !49
  %arrayidx = getelementptr inbounds i8, ptr %5, i64 %6, !dbg !48
  store i8 %conv, ptr %arrayidx, align 1, !dbg !50
  br label %for.inc, !dbg !48

for.inc:                                          ; preds = %for.body
  %7 = load i64, ptr %i, align 8, !dbg !51
  %inc = add nsw i64 %7, 1, !dbg !51
  store i64 %inc, ptr %i, align 8, !dbg !51
  br label %for.cond, !dbg !52, !llvm.loop !53

for.end:                                          ; preds = %for.cond
  %8 = load ptr, ptr %b, align 8, !dbg !56
  %9 = load i32, ptr %k.addr, align 4, !dbg !57
  %idx.ext = sext i32 %9 to i64, !dbg !58
  %add.ptr = getelementptr inbounds i8, ptr %8, i64 %idx.ext, !dbg !58
  store ptr %add.ptr, ptr %retval, align 8, !dbg !59
  br label %return, !dbg !59

return:                                           ; preds = %for.end, %if.then
  %10 = load ptr, ptr %retval, align 8, !dbg !60
  ret ptr %10, !dbg !60
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { allocsize(0) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!12}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "rh.c", directory: ".", checksumkind: CSK_MD5, checksum: "2ff9f09df5cabb1f628a5e6d26e56e00")
!9 = !{!10, !11}
!10 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!11 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!12 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!13 = distinct !DISubprogram(name: "rh", scope: !8, file: !8, line: 6, type: !14, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !19)
!14 = !DISubroutineType(types: !15)
!15 = !{!16, !17, !18}
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !11, size: 64)
!17 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!18 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!19 = !{}
!20 = !DILocalVariable(name: "n", arg: 1, scope: !13, file: !8, line: 6, type: !17)
!21 = !DILocation(line: 6, column: 15, scope: !13)
!22 = !DILocalVariable(name: "k", arg: 2, scope: !13, file: !8, line: 6, type: !18)
!23 = !DILocation(line: 6, column: 22, scope: !13)
!24 = !DILocalVariable(name: "b", scope: !13, file: !8, line: 8, type: !16)
!25 = !DILocation(line: 8, column: 8, scope: !13)
!26 = !DILocalVariable(name: "i", scope: !13, file: !8, line: 9, type: !17)
!27 = !DILocation(line: 9, column: 7, scope: !13)
!28 = !DILocation(line: 11, column: 6, scope: !29)
!29 = distinct !DILexicalBlock(scope: !13, file: !8, line: 11, column: 6)
!30 = !DILocation(line: 11, column: 8, scope: !29)
!31 = !DILocation(line: 11, column: 13, scope: !29)
!32 = !DILocation(line: 11, column: 28, scope: !29)
!33 = !DILocation(line: 11, column: 21, scope: !29)
!34 = !DILocation(line: 11, column: 19, scope: !29)
!35 = !DILocation(line: 11, column: 32, scope: !29)
!36 = !DILocation(line: 12, column: 3, scope: !29)
!37 = !DILocation(line: 13, column: 9, scope: !38)
!38 = distinct !DILexicalBlock(scope: !13, file: !8, line: 13, column: 2)
!39 = !DILocation(line: 13, column: 7, scope: !38)
!40 = !DILocation(line: 13, column: 14, scope: !41)
!41 = distinct !DILexicalBlock(scope: !38, file: !8, line: 13, column: 2)
!42 = !DILocation(line: 13, column: 18, scope: !41)
!43 = !DILocation(line: 13, column: 16, scope: !41)
!44 = !DILocation(line: 13, column: 2, scope: !38)
!45 = !DILocation(line: 14, column: 17, scope: !41)
!46 = !DILocation(line: 14, column: 19, scope: !41)
!47 = !DILocation(line: 14, column: 10, scope: !41)
!48 = !DILocation(line: 14, column: 3, scope: !41)
!49 = !DILocation(line: 14, column: 5, scope: !41)
!50 = !DILocation(line: 14, column: 8, scope: !41)
!51 = !DILocation(line: 13, column: 22, scope: !41)
!52 = !DILocation(line: 13, column: 2, scope: !41)
!53 = distinct !{!53, !44, !54, !55}
!54 = !DILocation(line: 14, column: 23, scope: !38)
!55 = !{!"llvm.loop.mustprogress"}
!56 = !DILocation(line: 15, column: 9, scope: !13)
!57 = !DILocation(line: 15, column: 13, scope: !13)
!58 = !DILocation(line: 15, column: 11, scope: !13)
!59 = !DILocation(line: 15, column: 2, scope: !13)
!60 = !DILocation(line: 16, column: 1, scope: !13)
