; ModuleID = 'unescape_packed_fixed.c'
source_filename = "unescape_packed_fixed.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @unescape_packed(ptr noundef %user_args, i64 noundef %size, ptr noundef %from, i64 noundef %k) #0 !dbg !12 {
entry:
  %retval = alloca ptr, align 8
  %user_args.addr = alloca ptr, align 8
  %size.addr = alloca i64, align 8
  %from.addr = alloca ptr, align 8
  %k.addr = alloca i64, align 8
  %to = alloca ptr, align 8
  store ptr %user_args, ptr %user_args.addr, align 8
    #dbg_declare(ptr %user_args.addr, !21, !DIExpression(), !22)
  store i64 %size, ptr %size.addr, align 8
    #dbg_declare(ptr %size.addr, !23, !DIExpression(), !24)
  store ptr %from, ptr %from.addr, align 8
    #dbg_declare(ptr %from.addr, !25, !DIExpression(), !26)
  store i64 %k, ptr %k.addr, align 8
    #dbg_declare(ptr %k.addr, !27, !DIExpression(), !28)
    #dbg_declare(ptr %to, !29, !DIExpression(), !30)
  %0 = load ptr, ptr %user_args.addr, align 8, !dbg !31
  store ptr %0, ptr %to, align 8, !dbg !33
  br label %for.cond, !dbg !34

for.cond:                                         ; preds = %for.inc, %entry
  %1 = load i64, ptr %k.addr, align 8, !dbg !35
  %cmp = icmp ne i64 %1, 0, !dbg !37
  br i1 %cmp, label %for.body, label %for.end, !dbg !38

for.body:                                         ; preds = %for.cond
  br label %while.cond, !dbg !39

while.cond:                                       ; preds = %if.end24, %for.body
  %2 = load ptr, ptr %from.addr, align 8, !dbg !41
  %3 = load i8, ptr %2, align 1, !dbg !42
  %tobool = icmp ne i8 %3, 0, !dbg !39
  br i1 %tobool, label %while.body, label %while.end, !dbg !39

while.body:                                       ; preds = %while.cond
  %4 = load ptr, ptr %from.addr, align 8, !dbg !43
  %arrayidx = getelementptr inbounds i8, ptr %4, i64 0, !dbg !43
  %5 = load i8, ptr %arrayidx, align 1, !dbg !43
  %conv = sext i8 %5 to i32, !dbg !43
  %cmp1 = icmp eq i32 %conv, 92, !dbg !46
  br i1 %cmp1, label %land.lhs.true, label %if.end, !dbg !47

land.lhs.true:                                    ; preds = %while.body
  %6 = load ptr, ptr %from.addr, align 8, !dbg !48
  %arrayidx3 = getelementptr inbounds i8, ptr %6, i64 1, !dbg !48
  %7 = load i8, ptr %arrayidx3, align 1, !dbg !48
  %conv4 = sext i8 %7 to i32, !dbg !48
  %cmp5 = icmp ne i32 %conv4, 0, !dbg !49
  br i1 %cmp5, label %land.lhs.true7, label %if.end, !dbg !50

land.lhs.true7:                                   ; preds = %land.lhs.true
  %8 = load ptr, ptr %from.addr, align 8, !dbg !51
  %arrayidx8 = getelementptr inbounds i8, ptr %8, i64 1, !dbg !51
  %9 = load i8, ptr %arrayidx8, align 1, !dbg !51
  %conv9 = zext i8 %9 to i32, !dbg !51
  %cmp10 = icmp eq i32 %conv9, 32, !dbg !51
  br i1 %cmp10, label %if.end, label %lor.lhs.false, !dbg !51

lor.lhs.false:                                    ; preds = %land.lhs.true7
  %10 = load ptr, ptr %from.addr, align 8, !dbg !51
  %arrayidx12 = getelementptr inbounds i8, ptr %10, i64 1, !dbg !51
  %11 = load i8, ptr %arrayidx12, align 1, !dbg !51
  %conv13 = zext i8 %11 to i32, !dbg !51
  %cmp14 = icmp sge i32 %conv13, 9, !dbg !51
  br i1 %cmp14, label %land.lhs.true16, label %if.then, !dbg !51

land.lhs.true16:                                  ; preds = %lor.lhs.false
  %12 = load ptr, ptr %from.addr, align 8, !dbg !51
  %arrayidx17 = getelementptr inbounds i8, ptr %12, i64 1, !dbg !51
  %13 = load i8, ptr %arrayidx17, align 1, !dbg !51
  %conv18 = zext i8 %13 to i32, !dbg !51
  %cmp19 = icmp sle i32 %conv18, 13, !dbg !51
  br i1 %cmp19, label %if.end, label %if.then, !dbg !50

if.then:                                          ; preds = %land.lhs.true16, %lor.lhs.false
  %14 = load ptr, ptr %from.addr, align 8, !dbg !52
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %14, i32 1, !dbg !52
  store ptr %incdec.ptr, ptr %from.addr, align 8, !dbg !52
  br label %if.end, !dbg !54

if.end:                                           ; preds = %if.then, %land.lhs.true16, %land.lhs.true7, %land.lhs.true, %while.body
  %15 = load i64, ptr %size.addr, align 8, !dbg !55
  %16 = load ptr, ptr %to, align 8, !dbg !57
  %17 = load ptr, ptr %user_args.addr, align 8, !dbg !58
  %sub.ptr.lhs.cast = ptrtoint ptr %16 to i64, !dbg !59
  %sub.ptr.rhs.cast = ptrtoint ptr %17 to i64, !dbg !59
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !59
  %sub = sub i64 %15, %sub.ptr.sub, !dbg !60
  %cmp21 = icmp ult i64 %sub, 1, !dbg !61
  br i1 %cmp21, label %if.then23, label %if.end24, !dbg !61

if.then23:                                        ; preds = %if.end
  store ptr null, ptr %retval, align 8, !dbg !62
  br label %return, !dbg !62

if.end24:                                         ; preds = %if.end
  %18 = load ptr, ptr %from.addr, align 8, !dbg !64
  %incdec.ptr25 = getelementptr inbounds nuw i8, ptr %18, i32 1, !dbg !64
  store ptr %incdec.ptr25, ptr %from.addr, align 8, !dbg !64
  %19 = load i8, ptr %18, align 1, !dbg !65
  %20 = load ptr, ptr %to, align 8, !dbg !66
  %incdec.ptr26 = getelementptr inbounds nuw i8, ptr %20, i32 1, !dbg !66
  store ptr %incdec.ptr26, ptr %to, align 8, !dbg !66
  store i8 %19, ptr %20, align 1, !dbg !67
  br label %while.cond, !dbg !39, !llvm.loop !68

while.end:                                        ; preds = %while.cond
  %21 = load i64, ptr %size.addr, align 8, !dbg !71
  %22 = load ptr, ptr %to, align 8, !dbg !73
  %23 = load ptr, ptr %user_args.addr, align 8, !dbg !74
  %sub.ptr.lhs.cast27 = ptrtoint ptr %22 to i64, !dbg !75
  %sub.ptr.rhs.cast28 = ptrtoint ptr %23 to i64, !dbg !75
  %sub.ptr.sub29 = sub i64 %sub.ptr.lhs.cast27, %sub.ptr.rhs.cast28, !dbg !75
  %sub30 = sub i64 %21, %sub.ptr.sub29, !dbg !76
  %cmp31 = icmp ult i64 %sub30, 1, !dbg !77
  br i1 %cmp31, label %if.then33, label %if.end34, !dbg !77

if.then33:                                        ; preds = %while.end
  store ptr null, ptr %retval, align 8, !dbg !78
  br label %return, !dbg !78

if.end34:                                         ; preds = %while.end
  %24 = load ptr, ptr %to, align 8, !dbg !80
  %incdec.ptr35 = getelementptr inbounds nuw i8, ptr %24, i32 1, !dbg !80
  store ptr %incdec.ptr35, ptr %to, align 8, !dbg !80
  store i8 32, ptr %24, align 1, !dbg !81
  br label %for.inc, !dbg !82

for.inc:                                          ; preds = %if.end34
  %25 = load i64, ptr %k.addr, align 8, !dbg !83
  %dec = add i64 %25, -1, !dbg !83
  store i64 %dec, ptr %k.addr, align 8, !dbg !83
  %26 = load ptr, ptr %from.addr, align 8, !dbg !84
  %incdec.ptr36 = getelementptr inbounds nuw i8, ptr %26, i32 1, !dbg !84
  store ptr %incdec.ptr36, ptr %from.addr, align 8, !dbg !84
  br label %for.cond, !dbg !85, !llvm.loop !86

for.end:                                          ; preds = %for.cond
  %27 = load ptr, ptr %to, align 8, !dbg !88
  %incdec.ptr37 = getelementptr inbounds i8, ptr %27, i32 -1, !dbg !88
  store ptr %incdec.ptr37, ptr %to, align 8, !dbg !88
  store i8 0, ptr %incdec.ptr37, align 1, !dbg !89
  %28 = load ptr, ptr %user_args.addr, align 8, !dbg !90
  store ptr %28, ptr %retval, align 8, !dbg !91
  br label %return, !dbg !91

return:                                           ; preds = %for.end, %if.then33, %if.then23
  %29 = load ptr, ptr %retval, align 8, !dbg !92
  ret ptr %29, !dbg !92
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
!8 = !DIFile(filename: "unescape_packed_fixed.c", directory: ".", checksumkind: CSK_MD5, checksum: "b76d06529b52c624f001454a9ef233a7")
!9 = !{!10}
!10 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!11 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!12 = distinct !DISubprogram(name: "unescape_packed", scope: !8, file: !8, line: 30, type: !13, scopeLine: 31, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!13 = !DISubroutineType(types: !14)
!14 = !{!15, !15, !17, !15, !17}
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !18, line: 18, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!19 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!20 = !{}
!21 = !DILocalVariable(name: "user_args", arg: 1, scope: !12, file: !8, line: 30, type: !15)
!22 = !DILocation(line: 30, column: 23, scope: !12)
!23 = !DILocalVariable(name: "size", arg: 2, scope: !12, file: !8, line: 30, type: !17)
!24 = !DILocation(line: 30, column: 41, scope: !12)
!25 = !DILocalVariable(name: "from", arg: 3, scope: !12, file: !8, line: 30, type: !15)
!26 = !DILocation(line: 30, column: 53, scope: !12)
!27 = !DILocalVariable(name: "k", arg: 4, scope: !12, file: !8, line: 30, type: !17)
!28 = !DILocation(line: 30, column: 66, scope: !12)
!29 = !DILocalVariable(name: "to", scope: !12, file: !8, line: 32, type: !15)
!30 = !DILocation(line: 32, column: 12, scope: !12)
!31 = !DILocation(line: 34, column: 13, scope: !32)
!32 = distinct !DILexicalBlock(scope: !12, file: !8, line: 34, column: 3)
!33 = !DILocation(line: 34, column: 11, scope: !32)
!34 = !DILocation(line: 34, column: 8, scope: !32)
!35 = !DILocation(line: 34, column: 24, scope: !36)
!36 = distinct !DILexicalBlock(scope: !32, file: !8, line: 34, column: 3)
!37 = !DILocation(line: 34, column: 26, scope: !36)
!38 = !DILocation(line: 34, column: 3, scope: !32)
!39 = !DILocation(line: 35, column: 7, scope: !40)
!40 = distinct !DILexicalBlock(scope: !36, file: !8, line: 34, column: 45)
!41 = !DILocation(line: 35, column: 15, scope: !40)
!42 = !DILocation(line: 35, column: 14, scope: !40)
!43 = !DILocation(line: 36, column: 8, scope: !44)
!44 = distinct !DILexicalBlock(scope: !45, file: !8, line: 36, column: 8)
!45 = distinct !DILexicalBlock(scope: !40, file: !8, line: 35, column: 21)
!46 = !DILocation(line: 36, column: 16, scope: !44)
!47 = !DILocation(line: 36, column: 24, scope: !44)
!48 = !DILocation(line: 36, column: 27, scope: !44)
!49 = !DILocation(line: 36, column: 35, scope: !44)
!50 = !DILocation(line: 36, column: 43, scope: !44)
!51 = !DILocation(line: 37, column: 6, scope: !44)
!52 = !DILocation(line: 38, column: 12, scope: !53)
!53 = distinct !DILexicalBlock(scope: !44, file: !8, line: 37, column: 39)
!54 = !DILocation(line: 39, column: 4, scope: !53)
!55 = !DILocation(line: 40, column: 8, scope: !56)
!56 = distinct !DILexicalBlock(scope: !45, file: !8, line: 40, column: 8)
!57 = !DILocation(line: 40, column: 16, scope: !56)
!58 = !DILocation(line: 40, column: 21, scope: !56)
!59 = !DILocation(line: 40, column: 19, scope: !56)
!60 = !DILocation(line: 40, column: 13, scope: !56)
!61 = !DILocation(line: 40, column: 32, scope: !56)
!62 = !DILocation(line: 41, column: 8, scope: !63)
!63 = distinct !DILexicalBlock(scope: !56, file: !8, line: 40, column: 37)
!64 = !DILocation(line: 43, column: 17, scope: !45)
!65 = !DILocation(line: 43, column: 12, scope: !45)
!66 = !DILocation(line: 43, column: 7, scope: !45)
!67 = !DILocation(line: 43, column: 10, scope: !45)
!68 = distinct !{!68, !39, !69, !70}
!69 = !DILocation(line: 44, column: 7, scope: !40)
!70 = !{!"llvm.loop.mustprogress"}
!71 = !DILocation(line: 45, column: 11, scope: !72)
!72 = distinct !DILexicalBlock(scope: !40, file: !8, line: 45, column: 11)
!73 = !DILocation(line: 45, column: 19, scope: !72)
!74 = !DILocation(line: 45, column: 24, scope: !72)
!75 = !DILocation(line: 45, column: 22, scope: !72)
!76 = !DILocation(line: 45, column: 16, scope: !72)
!77 = !DILocation(line: 45, column: 35, scope: !72)
!78 = !DILocation(line: 46, column: 4, scope: !79)
!79 = distinct !DILexicalBlock(scope: !72, file: !8, line: 45, column: 40)
!80 = !DILocation(line: 48, column: 10, scope: !40)
!81 = !DILocation(line: 48, column: 13, scope: !40)
!82 = !DILocation(line: 49, column: 3, scope: !40)
!83 = !DILocation(line: 34, column: 33, scope: !36)
!84 = !DILocation(line: 34, column: 41, scope: !36)
!85 = !DILocation(line: 34, column: 3, scope: !36)
!86 = distinct !{!86, !38, !87, !70}
!87 = !DILocation(line: 49, column: 3, scope: !32)
!88 = !DILocation(line: 50, column: 4, scope: !12)
!89 = !DILocation(line: 50, column: 9, scope: !12)
!90 = !DILocation(line: 51, column: 13, scope: !12)
!91 = !DILocation(line: 51, column: 6, scope: !12)
!92 = !DILocation(line: 52, column: 1, scope: !12)
