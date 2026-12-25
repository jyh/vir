; ModuleID = 'or1.c'
source_filename = "or1.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @or1(ptr noundef %base, ptr noundef %end, ptr noundef %src) #0 !dbg !10 {
entry:
  %retval = alloca i32, align 4
  %base.addr = alloca ptr, align 8
  %end.addr = alloca ptr, align 8
  %src.addr = alloca ptr, align 8
  %p = alloca ptr, align 8
  %s = alloca i32, align 4
  %n = alloca i32, align 4
  %c = alloca i32, align 4
  store ptr %base, ptr %base.addr, align 8
    #dbg_declare(ptr %base.addr, !18, !DIExpression(), !19)
  store ptr %end, ptr %end.addr, align 8
    #dbg_declare(ptr %end.addr, !20, !DIExpression(), !21)
  store ptr %src, ptr %src.addr, align 8
    #dbg_declare(ptr %src.addr, !22, !DIExpression(), !23)
    #dbg_declare(ptr %p, !24, !DIExpression(), !25)
  %0 = load ptr, ptr %src.addr, align 8, !dbg !26
  store ptr %0, ptr %p, align 8, !dbg !25
    #dbg_declare(ptr %s, !27, !DIExpression(), !28)
  store i32 0, ptr %s, align 4, !dbg !28
    #dbg_declare(ptr %n, !29, !DIExpression(), !30)
  store i32 0, ptr %n, align 4, !dbg !30
  br label %while.cond, !dbg !31

while.cond:                                       ; preds = %if.end16, %entry
  %1 = load ptr, ptr %end.addr, align 8, !dbg !32
  %2 = load ptr, ptr %p, align 8, !dbg !33
  %sub.ptr.lhs.cast = ptrtoint ptr %1 to i64, !dbg !34
  %sub.ptr.rhs.cast = ptrtoint ptr %2 to i64, !dbg !34
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !34
  %cmp = icmp sgt i64 %sub.ptr.sub, 0, !dbg !35
  br i1 %cmp, label %land.rhs, label %land.end, !dbg !36

land.rhs:                                         ; preds = %while.cond
  %3 = load i32, ptr %n, align 4, !dbg !37
  %cmp1 = icmp slt i32 %3, 8, !dbg !38
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %4 = phi i1 [ false, %while.cond ], [ %cmp1, %land.rhs ], !dbg !39
  br i1 %4, label %while.body, label %while.end, !dbg !31

while.body:                                       ; preds = %land.end
    #dbg_declare(ptr %c, !40, !DIExpression(), !42)
  %5 = load ptr, ptr %p, align 8, !dbg !43
  %6 = load i8, ptr %5, align 1, !dbg !44
  %conv = zext i8 %6 to i32, !dbg !44
  store i32 %conv, ptr %c, align 4, !dbg !42
  %7 = load i32, ptr %s, align 4, !dbg !45
  %mul = mul nsw i32 %7, 3, !dbg !46
  %8 = load i32, ptr %c, align 4, !dbg !47
  %add = add nsw i32 %mul, %8, !dbg !48
  store i32 %add, ptr %s, align 4, !dbg !49
  %9 = load i32, ptr %c, align 4, !dbg !50
  %cmp2 = icmp sge i32 %9, 128, !dbg !52
  br i1 %cmp2, label %land.lhs.true, label %if.else, !dbg !53

land.lhs.true:                                    ; preds = %while.body
  %10 = load i32, ptr %c, align 4, !dbg !54
  %sub = sub nsw i32 %10, 128, !dbg !55
  %conv4 = sext i32 %sub to i64, !dbg !54
  %11 = load ptr, ptr %end.addr, align 8, !dbg !56
  %12 = load ptr, ptr %base.addr, align 8, !dbg !57
  %sub.ptr.lhs.cast5 = ptrtoint ptr %11 to i64, !dbg !58
  %sub.ptr.rhs.cast6 = ptrtoint ptr %12 to i64, !dbg !58
  %sub.ptr.sub7 = sub i64 %sub.ptr.lhs.cast5, %sub.ptr.rhs.cast6, !dbg !58
  %cmp8 = icmp slt i64 %conv4, %sub.ptr.sub7, !dbg !59
  br i1 %cmp8, label %if.then, label %if.else, !dbg !53

if.then:                                          ; preds = %land.lhs.true
  %13 = load ptr, ptr %base.addr, align 8, !dbg !60
  %14 = load i32, ptr %c, align 4, !dbg !61
  %sub10 = sub nsw i32 %14, 128, !dbg !62
  %idx.ext = sext i32 %sub10 to i64, !dbg !63
  %add.ptr = getelementptr inbounds i8, ptr %13, i64 %idx.ext, !dbg !63
  store ptr %add.ptr, ptr %p, align 8, !dbg !64
  br label %if.end16, !dbg !65

if.else:                                          ; preds = %land.lhs.true, %while.body
  %15 = load i32, ptr %c, align 4, !dbg !66
  %cmp11 = icmp sge i32 %15, 128, !dbg !68
  br i1 %cmp11, label %if.then13, label %if.else14, !dbg !68

if.then13:                                        ; preds = %if.else
  store i32 -1, ptr %retval, align 4, !dbg !69
  br label %return, !dbg !69

if.else14:                                        ; preds = %if.else
  %16 = load ptr, ptr %p, align 8, !dbg !70
  %add.ptr15 = getelementptr inbounds i8, ptr %16, i64 1, !dbg !71
  store ptr %add.ptr15, ptr %p, align 8, !dbg !72
  br label %if.end

if.end:                                           ; preds = %if.else14
  br label %if.end16

if.end16:                                         ; preds = %if.end, %if.then
  %17 = load i32, ptr %n, align 4, !dbg !73
  %add17 = add nsw i32 %17, 1, !dbg !74
  store i32 %add17, ptr %n, align 4, !dbg !75
  br label %while.cond, !dbg !31, !llvm.loop !76

while.end:                                        ; preds = %land.end
  %18 = load i32, ptr %s, align 4, !dbg !79
  store i32 %18, ptr %retval, align 4, !dbg !80
  br label %return, !dbg !80

return:                                           ; preds = %while.end, %if.then13
  %19 = load i32, ptr %retval, align 4, !dbg !81
  ret i32 %19, !dbg !81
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
!8 = !DIFile(filename: "or1.c", directory: ".", checksumkind: CSK_MD5, checksum: "8cdab5aae53a53abf1bd1aff1c90dd93")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "or1", scope: !8, file: !8, line: 4, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !14, !14}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !16)
!16 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!17 = !{}
!18 = !DILocalVariable(name: "base", arg: 1, scope: !10, file: !8, line: 4, type: !14)
!19 = !DILocation(line: 4, column: 30, scope: !10)
!20 = !DILocalVariable(name: "end", arg: 2, scope: !10, file: !8, line: 4, type: !14)
!21 = !DILocation(line: 4, column: 57, scope: !10)
!22 = !DILocalVariable(name: "src", arg: 3, scope: !10, file: !8, line: 4, type: !14)
!23 = !DILocation(line: 4, column: 83, scope: !10)
!24 = !DILocalVariable(name: "p", scope: !10, file: !8, line: 6, type: !14)
!25 = !DILocation(line: 6, column: 23, scope: !10)
!26 = !DILocation(line: 6, column: 27, scope: !10)
!27 = !DILocalVariable(name: "s", scope: !10, file: !8, line: 7, type: !13)
!28 = !DILocation(line: 7, column: 6, scope: !10)
!29 = !DILocalVariable(name: "n", scope: !10, file: !8, line: 7, type: !13)
!30 = !DILocation(line: 7, column: 13, scope: !10)
!31 = !DILocation(line: 8, column: 2, scope: !10)
!32 = !DILocation(line: 8, column: 9, scope: !10)
!33 = !DILocation(line: 8, column: 15, scope: !10)
!34 = !DILocation(line: 8, column: 13, scope: !10)
!35 = !DILocation(line: 8, column: 17, scope: !10)
!36 = !DILocation(line: 8, column: 21, scope: !10)
!37 = !DILocation(line: 8, column: 24, scope: !10)
!38 = !DILocation(line: 8, column: 26, scope: !10)
!39 = !DILocation(line: 0, scope: !10)
!40 = !DILocalVariable(name: "c", scope: !41, file: !8, line: 9, type: !13)
!41 = distinct !DILexicalBlock(scope: !10, file: !8, line: 8, column: 31)
!42 = !DILocation(line: 9, column: 7, scope: !41)
!43 = !DILocation(line: 9, column: 12, scope: !41)
!44 = !DILocation(line: 9, column: 11, scope: !41)
!45 = !DILocation(line: 10, column: 7, scope: !41)
!46 = !DILocation(line: 10, column: 9, scope: !41)
!47 = !DILocation(line: 10, column: 15, scope: !41)
!48 = !DILocation(line: 10, column: 13, scope: !41)
!49 = !DILocation(line: 10, column: 5, scope: !41)
!50 = !DILocation(line: 11, column: 7, scope: !51)
!51 = distinct !DILexicalBlock(scope: !41, file: !8, line: 11, column: 7)
!52 = !DILocation(line: 11, column: 9, scope: !51)
!53 = !DILocation(line: 11, column: 16, scope: !51)
!54 = !DILocation(line: 11, column: 19, scope: !51)
!55 = !DILocation(line: 11, column: 21, scope: !51)
!56 = !DILocation(line: 11, column: 29, scope: !51)
!57 = !DILocation(line: 11, column: 35, scope: !51)
!58 = !DILocation(line: 11, column: 33, scope: !51)
!59 = !DILocation(line: 11, column: 27, scope: !51)
!60 = !DILocation(line: 12, column: 8, scope: !51)
!61 = !DILocation(line: 12, column: 16, scope: !51)
!62 = !DILocation(line: 12, column: 18, scope: !51)
!63 = !DILocation(line: 12, column: 13, scope: !51)
!64 = !DILocation(line: 12, column: 6, scope: !51)
!65 = !DILocation(line: 12, column: 4, scope: !51)
!66 = !DILocation(line: 13, column: 12, scope: !67)
!67 = distinct !DILexicalBlock(scope: !51, file: !8, line: 13, column: 12)
!68 = !DILocation(line: 13, column: 14, scope: !67)
!69 = !DILocation(line: 14, column: 4, scope: !67)
!70 = !DILocation(line: 16, column: 8, scope: !67)
!71 = !DILocation(line: 16, column: 10, scope: !67)
!72 = !DILocation(line: 16, column: 6, scope: !67)
!73 = !DILocation(line: 17, column: 7, scope: !41)
!74 = !DILocation(line: 17, column: 9, scope: !41)
!75 = !DILocation(line: 17, column: 5, scope: !41)
!76 = distinct !{!76, !31, !77, !78}
!77 = !DILocation(line: 18, column: 2, scope: !10)
!78 = !{!"llvm.loop.mustprogress"}
!79 = !DILocation(line: 19, column: 9, scope: !10)
!80 = !DILocation(line: 19, column: 2, scope: !10)
!81 = !DILocation(line: 20, column: 1, scope: !10)
