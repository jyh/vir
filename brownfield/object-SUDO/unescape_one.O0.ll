; ModuleID = 'unescape_one.c'
source_filename = "unescape_one.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @unescape_one(ptr noundef %user_args, i64 noundef %size, ptr noundef %from) #0 !dbg !12 {
entry:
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

while.cond:                                       ; preds = %if.end, %entry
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
  %conv3 = zext i8 %6 to i32, !dbg !39
  %cmp4 = icmp eq i32 %conv3, 32, !dbg !39
  br i1 %cmp4, label %if.end, label %lor.lhs.false, !dbg !39

lor.lhs.false:                                    ; preds = %land.lhs.true
  %7 = load ptr, ptr %from.addr, align 8, !dbg !39
  %arrayidx6 = getelementptr inbounds i8, ptr %7, i64 1, !dbg !39
  %8 = load i8, ptr %arrayidx6, align 1, !dbg !39
  %conv7 = zext i8 %8 to i32, !dbg !39
  %cmp8 = icmp sge i32 %conv7, 9, !dbg !39
  br i1 %cmp8, label %land.lhs.true10, label %if.then, !dbg !39

land.lhs.true10:                                  ; preds = %lor.lhs.false
  %9 = load ptr, ptr %from.addr, align 8, !dbg !39
  %arrayidx11 = getelementptr inbounds i8, ptr %9, i64 1, !dbg !39
  %10 = load i8, ptr %arrayidx11, align 1, !dbg !39
  %conv12 = zext i8 %10 to i32, !dbg !39
  %cmp13 = icmp sle i32 %conv12, 13, !dbg !39
  br i1 %cmp13, label %if.end, label %if.then, !dbg !38

if.then:                                          ; preds = %land.lhs.true10, %lor.lhs.false
  %11 = load ptr, ptr %from.addr, align 8, !dbg !40
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %11, i32 1, !dbg !40
  store ptr %incdec.ptr, ptr %from.addr, align 8, !dbg !40
  br label %if.end, !dbg !41

if.end:                                           ; preds = %if.then, %land.lhs.true10, %land.lhs.true, %while.body
  %12 = load ptr, ptr %from.addr, align 8, !dbg !42
  %incdec.ptr15 = getelementptr inbounds nuw i8, ptr %12, i32 1, !dbg !42
  store ptr %incdec.ptr15, ptr %from.addr, align 8, !dbg !42
  %13 = load i8, ptr %12, align 1, !dbg !43
  %14 = load ptr, ptr %to, align 8, !dbg !44
  %incdec.ptr16 = getelementptr inbounds nuw i8, ptr %14, i32 1, !dbg !44
  store ptr %incdec.ptr16, ptr %to, align 8, !dbg !44
  store i8 %13, ptr %14, align 1, !dbg !45
  br label %while.cond, !dbg !31, !llvm.loop !46

while.end:                                        ; preds = %while.cond
  %15 = load ptr, ptr %to, align 8, !dbg !49
  %incdec.ptr17 = getelementptr inbounds nuw i8, ptr %15, i32 1, !dbg !49
  store ptr %incdec.ptr17, ptr %to, align 8, !dbg !49
  store i8 32, ptr %15, align 1, !dbg !50
  %16 = load ptr, ptr %to, align 8, !dbg !51
  %incdec.ptr18 = getelementptr inbounds i8, ptr %16, i32 -1, !dbg !51
  store ptr %incdec.ptr18, ptr %to, align 8, !dbg !51
  store i8 0, ptr %incdec.ptr18, align 1, !dbg !52
  %17 = load ptr, ptr %user_args.addr, align 8, !dbg !53
  ret ptr %17, !dbg !54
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
!8 = !DIFile(filename: "unescape_one.c", directory: ".", checksumkind: CSK_MD5, checksum: "212cebf9dad8ba914d4711e833752562")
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
!39 = !DILocation(line: 36, column: 28, scope: !35)
!40 = !DILocation(line: 37, column: 12, scope: !35)
!41 = !DILocation(line: 37, column: 8, scope: !35)
!42 = !DILocation(line: 38, column: 17, scope: !36)
!43 = !DILocation(line: 38, column: 12, scope: !36)
!44 = !DILocation(line: 38, column: 7, scope: !36)
!45 = !DILocation(line: 38, column: 10, scope: !36)
!46 = distinct !{!46, !31, !47, !48}
!47 = !DILocation(line: 39, column: 7, scope: !12)
!48 = !{!"llvm.loop.mustprogress"}
!49 = !DILocation(line: 40, column: 10, scope: !12)
!50 = !DILocation(line: 40, column: 13, scope: !12)
!51 = !DILocation(line: 41, column: 4, scope: !12)
!52 = !DILocation(line: 41, column: 9, scope: !12)
!53 = !DILocation(line: 42, column: 13, scope: !12)
!54 = !DILocation(line: 42, column: 6, scope: !12)
