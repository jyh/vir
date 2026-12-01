; ModuleID = 'unescape_one_fixed.c'
source_filename = "unescape_one_fixed.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @unescape_one(ptr noundef %user_args, i64 noundef %size, ptr noundef %from) #0 !dbg !12 {
entry:
  %retval = alloca ptr, align 8
  %user_args.addr = alloca ptr, align 8
  %size.addr = alloca i64, align 8
  %from.addr = alloca ptr, align 8
  %to = alloca ptr, align 8
  store ptr %user_args, ptr %user_args.addr, align 8
    #dbg_declare(ptr %user_args.addr, !21, !DIExpression(), !22)
  store i64 %size, ptr %size.addr, align 8
    #dbg_declare(ptr %size.addr, !23, !DIExpression(), !24)
  store ptr %from, ptr %from.addr, align 8
    #dbg_declare(ptr %from.addr, !25, !DIExpression(), !26)
    #dbg_declare(ptr %to, !27, !DIExpression(), !28)
  %0 = load ptr, ptr %user_args.addr, align 8, !dbg !29
  store ptr %0, ptr %to, align 8, !dbg !30
  br label %while.cond, !dbg !31

while.cond:                                       ; preds = %if.end23, %entry
  %1 = load ptr, ptr %from.addr, align 8, !dbg !32
  %2 = load i8, ptr %1, align 1, !dbg !33
  %tobool = icmp ne i8 %2, 0, !dbg !31
  br i1 %tobool, label %while.body, label %while.end, !dbg !31

while.body:                                       ; preds = %while.cond
  %3 = load ptr, ptr %from.addr, align 8, !dbg !34
  %arrayidx = getelementptr inbounds i8, ptr %3, i64 0, !dbg !34
  %4 = load i8, ptr %arrayidx, align 1, !dbg !34
  %conv = sext i8 %4 to i32, !dbg !34
  %cmp = icmp eq i32 %conv, 92, !dbg !37
  br i1 %cmp, label %land.lhs.true, label %if.end, !dbg !38

land.lhs.true:                                    ; preds = %while.body
  %5 = load ptr, ptr %from.addr, align 8, !dbg !39
  %arrayidx2 = getelementptr inbounds i8, ptr %5, i64 1, !dbg !39
  %6 = load i8, ptr %arrayidx2, align 1, !dbg !39
  %conv3 = sext i8 %6 to i32, !dbg !39
  %cmp4 = icmp ne i32 %conv3, 0, !dbg !40
  br i1 %cmp4, label %land.lhs.true6, label %if.end, !dbg !41

land.lhs.true6:                                   ; preds = %land.lhs.true
  %7 = load ptr, ptr %from.addr, align 8, !dbg !42
  %arrayidx7 = getelementptr inbounds i8, ptr %7, i64 1, !dbg !42
  %8 = load i8, ptr %arrayidx7, align 1, !dbg !42
  %conv8 = zext i8 %8 to i32, !dbg !42
  %cmp9 = icmp eq i32 %conv8, 32, !dbg !42
  br i1 %cmp9, label %if.end, label %lor.lhs.false, !dbg !42

lor.lhs.false:                                    ; preds = %land.lhs.true6
  %9 = load ptr, ptr %from.addr, align 8, !dbg !42
  %arrayidx11 = getelementptr inbounds i8, ptr %9, i64 1, !dbg !42
  %10 = load i8, ptr %arrayidx11, align 1, !dbg !42
  %conv12 = zext i8 %10 to i32, !dbg !42
  %cmp13 = icmp sge i32 %conv12, 9, !dbg !42
  br i1 %cmp13, label %land.lhs.true15, label %if.then, !dbg !42

land.lhs.true15:                                  ; preds = %lor.lhs.false
  %11 = load ptr, ptr %from.addr, align 8, !dbg !42
  %arrayidx16 = getelementptr inbounds i8, ptr %11, i64 1, !dbg !42
  %12 = load i8, ptr %arrayidx16, align 1, !dbg !42
  %conv17 = zext i8 %12 to i32, !dbg !42
  %cmp18 = icmp sle i32 %conv17, 13, !dbg !42
  br i1 %cmp18, label %if.end, label %if.then, !dbg !41

if.then:                                          ; preds = %land.lhs.true15, %lor.lhs.false
  %13 = load ptr, ptr %from.addr, align 8, !dbg !43
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %13, i32 1, !dbg !43
  store ptr %incdec.ptr, ptr %from.addr, align 8, !dbg !43
  br label %if.end, !dbg !45

if.end:                                           ; preds = %if.then, %land.lhs.true15, %land.lhs.true6, %land.lhs.true, %while.body
  %14 = load i64, ptr %size.addr, align 8, !dbg !46
  %15 = load ptr, ptr %to, align 8, !dbg !48
  %16 = load ptr, ptr %user_args.addr, align 8, !dbg !49
  %sub.ptr.lhs.cast = ptrtoint ptr %15 to i64, !dbg !50
  %sub.ptr.rhs.cast = ptrtoint ptr %16 to i64, !dbg !50
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !50
  %sub = sub i64 %14, %sub.ptr.sub, !dbg !51
  %cmp20 = icmp ult i64 %sub, 1, !dbg !52
  br i1 %cmp20, label %if.then22, label %if.end23, !dbg !52

if.then22:                                        ; preds = %if.end
  store ptr null, ptr %retval, align 8, !dbg !53
  br label %return, !dbg !53

if.end23:                                         ; preds = %if.end
  %17 = load ptr, ptr %from.addr, align 8, !dbg !55
  %incdec.ptr24 = getelementptr inbounds nuw i8, ptr %17, i32 1, !dbg !55
  store ptr %incdec.ptr24, ptr %from.addr, align 8, !dbg !55
  %18 = load i8, ptr %17, align 1, !dbg !56
  %19 = load ptr, ptr %to, align 8, !dbg !57
  %incdec.ptr25 = getelementptr inbounds nuw i8, ptr %19, i32 1, !dbg !57
  store ptr %incdec.ptr25, ptr %to, align 8, !dbg !57
  store i8 %18, ptr %19, align 1, !dbg !58
  br label %while.cond, !dbg !31, !llvm.loop !59

while.end:                                        ; preds = %while.cond
  %20 = load i64, ptr %size.addr, align 8, !dbg !62
  %21 = load ptr, ptr %to, align 8, !dbg !64
  %22 = load ptr, ptr %user_args.addr, align 8, !dbg !65
  %sub.ptr.lhs.cast26 = ptrtoint ptr %21 to i64, !dbg !66
  %sub.ptr.rhs.cast27 = ptrtoint ptr %22 to i64, !dbg !66
  %sub.ptr.sub28 = sub i64 %sub.ptr.lhs.cast26, %sub.ptr.rhs.cast27, !dbg !66
  %sub29 = sub i64 %20, %sub.ptr.sub28, !dbg !67
  %cmp30 = icmp ult i64 %sub29, 1, !dbg !68
  br i1 %cmp30, label %if.then32, label %if.end33, !dbg !68

if.then32:                                        ; preds = %while.end
  store ptr null, ptr %retval, align 8, !dbg !69
  br label %return, !dbg !69

if.end33:                                         ; preds = %while.end
  %23 = load ptr, ptr %to, align 8, !dbg !71
  %incdec.ptr34 = getelementptr inbounds nuw i8, ptr %23, i32 1, !dbg !71
  store ptr %incdec.ptr34, ptr %to, align 8, !dbg !71
  store i8 32, ptr %23, align 1, !dbg !72
  %24 = load ptr, ptr %to, align 8, !dbg !73
  %incdec.ptr35 = getelementptr inbounds i8, ptr %24, i32 -1, !dbg !73
  store ptr %incdec.ptr35, ptr %to, align 8, !dbg !73
  store i8 0, ptr %incdec.ptr35, align 1, !dbg !74
  %25 = load ptr, ptr %user_args.addr, align 8, !dbg !75
  store ptr %25, ptr %retval, align 8, !dbg !76
  br label %return, !dbg !76

return:                                           ; preds = %if.end33, %if.then32, %if.then22
  %26 = load ptr, ptr %retval, align 8, !dbg !77
  ret ptr %26, !dbg !77
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!11}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "unescape_one_fixed.c", directory: ".", checksumkind: CSK_MD5, checksum: "b8fa03c9f156e557c6033927f3370e81")
!9 = !{!10}
!10 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!11 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!12 = distinct !DISubprogram(name: "unescape_one", scope: !8, file: !8, line: 30, type: !13, scopeLine: 31, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!13 = !DISubroutineType(types: !14)
!14 = !{!15, !15, !17, !15}
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !18, line: 18, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!19 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!20 = !{}
!21 = !DILocalVariable(name: "user_args", arg: 1, scope: !12, file: !8, line: 30, type: !15)
!22 = !DILocation(line: 30, column: 20, scope: !12)
!23 = !DILocalVariable(name: "size", arg: 2, scope: !12, file: !8, line: 30, type: !17)
!24 = !DILocation(line: 30, column: 38, scope: !12)
!25 = !DILocalVariable(name: "from", arg: 3, scope: !12, file: !8, line: 30, type: !15)
!26 = !DILocation(line: 30, column: 50, scope: !12)
!27 = !DILocalVariable(name: "to", scope: !12, file: !8, line: 32, type: !15)
!28 = !DILocation(line: 32, column: 12, scope: !12)
!29 = !DILocation(line: 34, column: 8, scope: !12)
!30 = !DILocation(line: 34, column: 6, scope: !12)
!31 = !DILocation(line: 35, column: 7, scope: !12)
!32 = !DILocation(line: 35, column: 15, scope: !12)
!33 = !DILocation(line: 35, column: 14, scope: !12)
!34 = !DILocation(line: 36, column: 8, scope: !35)
!35 = distinct !DILexicalBlock(scope: !36, file: !8, line: 36, column: 8)
!36 = distinct !DILexicalBlock(scope: !12, file: !8, line: 35, column: 21)
!37 = !DILocation(line: 36, column: 16, scope: !35)
!38 = !DILocation(line: 36, column: 24, scope: !35)
!39 = !DILocation(line: 36, column: 27, scope: !35)
!40 = !DILocation(line: 36, column: 35, scope: !35)
!41 = !DILocation(line: 36, column: 43, scope: !35)
!42 = !DILocation(line: 37, column: 6, scope: !35)
!43 = !DILocation(line: 38, column: 12, scope: !44)
!44 = distinct !DILexicalBlock(scope: !35, file: !8, line: 37, column: 39)
!45 = !DILocation(line: 39, column: 4, scope: !44)
!46 = !DILocation(line: 40, column: 8, scope: !47)
!47 = distinct !DILexicalBlock(scope: !36, file: !8, line: 40, column: 8)
!48 = !DILocation(line: 40, column: 16, scope: !47)
!49 = !DILocation(line: 40, column: 21, scope: !47)
!50 = !DILocation(line: 40, column: 19, scope: !47)
!51 = !DILocation(line: 40, column: 13, scope: !47)
!52 = !DILocation(line: 40, column: 32, scope: !47)
!53 = !DILocation(line: 41, column: 8, scope: !54)
!54 = distinct !DILexicalBlock(scope: !47, file: !8, line: 40, column: 37)
!55 = !DILocation(line: 43, column: 17, scope: !36)
!56 = !DILocation(line: 43, column: 12, scope: !36)
!57 = !DILocation(line: 43, column: 7, scope: !36)
!58 = !DILocation(line: 43, column: 10, scope: !36)
!59 = distinct !{!59, !31, !60, !61}
!60 = !DILocation(line: 44, column: 7, scope: !12)
!61 = !{!"llvm.loop.mustprogress"}
!62 = !DILocation(line: 45, column: 11, scope: !63)
!63 = distinct !DILexicalBlock(scope: !12, file: !8, line: 45, column: 11)
!64 = !DILocation(line: 45, column: 19, scope: !63)
!65 = !DILocation(line: 45, column: 24, scope: !63)
!66 = !DILocation(line: 45, column: 22, scope: !63)
!67 = !DILocation(line: 45, column: 16, scope: !63)
!68 = !DILocation(line: 45, column: 35, scope: !63)
!69 = !DILocation(line: 46, column: 4, scope: !70)
!70 = distinct !DILexicalBlock(scope: !63, file: !8, line: 45, column: 40)
!71 = !DILocation(line: 48, column: 10, scope: !12)
!72 = !DILocation(line: 48, column: 13, scope: !12)
!73 = !DILocation(line: 49, column: 4, scope: !12)
!74 = !DILocation(line: 49, column: 9, scope: !12)
!75 = !DILocation(line: 50, column: 13, scope: !12)
!76 = !DILocation(line: 50, column: 6, scope: !12)
!77 = !DILocation(line: 51, column: 1, scope: !12)
