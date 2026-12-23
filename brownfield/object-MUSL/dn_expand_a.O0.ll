; ModuleID = 'dn_expand_a.c'
source_filename = "dn_expand_a.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @__dn_expand(ptr noundef %base, i32 noundef %n, i32 noundef %off, ptr noundef %dest, i32 noundef %space) #0 !dbg !10 {
entry:
  %retval = alloca i32, align 4
  %base.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %off.addr = alloca i32, align 4
  %dest.addr = alloca ptr, align 8
  %space.addr = alloca i32, align 4
  %end = alloca ptr, align 8
  %src = alloca ptr, align 8
  %p = alloca ptr, align 8
  %len = alloca i32, align 4
  %j = alloca i32, align 4
  store ptr %base, ptr %base.addr, align 8
    #dbg_declare(ptr %base.addr, !20, !DIExpression(), !21)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !22, !DIExpression(), !23)
  store i32 %off, ptr %off.addr, align 4
    #dbg_declare(ptr %off.addr, !24, !DIExpression(), !25)
  store ptr %dest, ptr %dest.addr, align 8
    #dbg_declare(ptr %dest.addr, !26, !DIExpression(), !27)
  store i32 %space, ptr %space.addr, align 4
    #dbg_declare(ptr %space.addr, !28, !DIExpression(), !29)
    #dbg_declare(ptr %end, !30, !DIExpression(), !31)
  %0 = load ptr, ptr %base.addr, align 8, !dbg !32
  %1 = load i32, ptr %n.addr, align 4, !dbg !33
  %idx.ext = sext i32 %1 to i64, !dbg !34
  %add.ptr = getelementptr inbounds i8, ptr %0, i64 %idx.ext, !dbg !34
  store ptr %add.ptr, ptr %end, align 8, !dbg !31
    #dbg_declare(ptr %src, !35, !DIExpression(), !36)
  %2 = load ptr, ptr %base.addr, align 8, !dbg !37
  %3 = load i32, ptr %off.addr, align 4, !dbg !38
  %idx.ext1 = sext i32 %3 to i64, !dbg !39
  %add.ptr2 = getelementptr inbounds i8, ptr %2, i64 %idx.ext1, !dbg !39
  store ptr %add.ptr2, ptr %src, align 8, !dbg !36
    #dbg_declare(ptr %p, !40, !DIExpression(), !41)
  %4 = load ptr, ptr %src, align 8, !dbg !42
  store ptr %4, ptr %p, align 8, !dbg !41
    #dbg_declare(ptr %len, !43, !DIExpression(), !44)
  store i32 -1, ptr %len, align 4, !dbg !44
    #dbg_declare(ptr %j, !45, !DIExpression(), !46)
  %5 = load i32, ptr %space.addr, align 4, !dbg !47
  %cmp = icmp sgt i32 %5, 256, !dbg !49
  br i1 %cmp, label %if.then, label %if.end, !dbg !49

if.then:                                          ; preds = %entry
  store i32 256, ptr %space.addr, align 4, !dbg !50
  br label %if.end, !dbg !51

if.end:                                           ; preds = %if.then, %entry
  %6 = load ptr, ptr %p, align 8, !dbg !52
  %7 = load ptr, ptr %end, align 8, !dbg !54
  %cmp3 = icmp eq ptr %6, %7, !dbg !55
  br i1 %cmp3, label %if.then4, label %lor.lhs.false, !dbg !56

lor.lhs.false:                                    ; preds = %if.end
  %8 = load ptr, ptr %p, align 8, !dbg !57
  %9 = load i8, ptr %8, align 1, !dbg !58
  %tobool = icmp ne i8 %9, 0, !dbg !58
  br i1 %tobool, label %if.end5, label %if.then4, !dbg !56

if.then4:                                         ; preds = %lor.lhs.false, %if.end
  store i32 -1, ptr %retval, align 4, !dbg !59
  br label %return, !dbg !59

if.end5:                                          ; preds = %lor.lhs.false
  br label %for.cond, !dbg !60

for.cond:                                         ; preds = %if.end65, %if.end5
  %10 = load ptr, ptr %p, align 8, !dbg !61
  %11 = load i8, ptr %10, align 1, !dbg !66
  %conv = zext i8 %11 to i32, !dbg !66
  %and = and i32 %conv, 192, !dbg !67
  %tobool6 = icmp ne i32 %and, 0, !dbg !67
  br i1 %tobool6, label %if.then7, label %if.else, !dbg !67

if.then7:                                         ; preds = %for.cond
  %12 = load ptr, ptr %p, align 8, !dbg !68
  %add.ptr8 = getelementptr inbounds i8, ptr %12, i64 1, !dbg !71
  %13 = load ptr, ptr %end, align 8, !dbg !72
  %cmp9 = icmp eq ptr %add.ptr8, %13, !dbg !73
  br i1 %cmp9, label %if.then11, label %if.end12, !dbg !73

if.then11:                                        ; preds = %if.then7
  store i32 -1, ptr %retval, align 4, !dbg !74
  br label %return, !dbg !74

if.end12:                                         ; preds = %if.then7
  %14 = load ptr, ptr %p, align 8, !dbg !75
  %arrayidx = getelementptr inbounds i8, ptr %14, i64 0, !dbg !75
  %15 = load i8, ptr %arrayidx, align 1, !dbg !75
  %conv13 = zext i8 %15 to i32, !dbg !75
  %and14 = and i32 %conv13, 63, !dbg !76
  %shl = shl i32 %and14, 8, !dbg !77
  %16 = load ptr, ptr %p, align 8, !dbg !78
  %arrayidx15 = getelementptr inbounds i8, ptr %16, i64 1, !dbg !78
  %17 = load i8, ptr %arrayidx15, align 1, !dbg !78
  %conv16 = zext i8 %17 to i32, !dbg !78
  %or = or i32 %shl, %conv16, !dbg !79
  store i32 %or, ptr %j, align 4, !dbg !80
  %18 = load i32, ptr %len, align 4, !dbg !81
  %cmp17 = icmp slt i32 %18, 0, !dbg !83
  br i1 %cmp17, label %if.then19, label %if.end22, !dbg !83

if.then19:                                        ; preds = %if.end12
  %19 = load ptr, ptr %p, align 8, !dbg !84
  %add.ptr20 = getelementptr inbounds i8, ptr %19, i64 2, !dbg !85
  %20 = load ptr, ptr %src, align 8, !dbg !86
  %sub.ptr.lhs.cast = ptrtoint ptr %add.ptr20 to i64, !dbg !87
  %sub.ptr.rhs.cast = ptrtoint ptr %20 to i64, !dbg !87
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !87
  %conv21 = trunc i64 %sub.ptr.sub to i32, !dbg !84
  store i32 %conv21, ptr %len, align 4, !dbg !88
  br label %if.end22, !dbg !89

if.end22:                                         ; preds = %if.then19, %if.end12
  %21 = load i32, ptr %j, align 4, !dbg !90
  %conv23 = sext i32 %21 to i64, !dbg !90
  %22 = load ptr, ptr %end, align 8, !dbg !92
  %23 = load ptr, ptr %base.addr, align 8, !dbg !93
  %sub.ptr.lhs.cast24 = ptrtoint ptr %22 to i64, !dbg !94
  %sub.ptr.rhs.cast25 = ptrtoint ptr %23 to i64, !dbg !94
  %sub.ptr.sub26 = sub i64 %sub.ptr.lhs.cast24, %sub.ptr.rhs.cast25, !dbg !94
  %cmp27 = icmp sge i64 %conv23, %sub.ptr.sub26, !dbg !95
  br i1 %cmp27, label %if.then29, label %if.end30, !dbg !95

if.then29:                                        ; preds = %if.end22
  store i32 -1, ptr %retval, align 4, !dbg !96
  br label %return, !dbg !96

if.end30:                                         ; preds = %if.end22
  %24 = load ptr, ptr %base.addr, align 8, !dbg !97
  %25 = load i32, ptr %j, align 4, !dbg !98
  %idx.ext31 = sext i32 %25 to i64, !dbg !99
  %add.ptr32 = getelementptr inbounds i8, ptr %24, i64 %idx.ext31, !dbg !99
  store ptr %add.ptr32, ptr %p, align 8, !dbg !100
  br label %if.end65, !dbg !101

if.else:                                          ; preds = %for.cond
  %26 = load ptr, ptr %p, align 8, !dbg !102
  %27 = load i8, ptr %26, align 1, !dbg !104
  %tobool33 = icmp ne i8 %27, 0, !dbg !104
  br i1 %tobool33, label %if.then34, label %if.else54, !dbg !104

if.then34:                                        ; preds = %if.else
  %28 = load ptr, ptr %p, align 8, !dbg !105
  %29 = load i8, ptr %28, align 1, !dbg !107
  %conv35 = zext i8 %29 to i32, !dbg !107
  %add = add nsw i32 %conv35, 1, !dbg !108
  store i32 %add, ptr %j, align 4, !dbg !109
  %30 = load i32, ptr %j, align 4, !dbg !110
  %conv36 = sext i32 %30 to i64, !dbg !110
  %31 = load ptr, ptr %end, align 8, !dbg !112
  %32 = load ptr, ptr %p, align 8, !dbg !113
  %sub.ptr.lhs.cast37 = ptrtoint ptr %31 to i64, !dbg !114
  %sub.ptr.rhs.cast38 = ptrtoint ptr %32 to i64, !dbg !114
  %sub.ptr.sub39 = sub i64 %sub.ptr.lhs.cast37, %sub.ptr.rhs.cast38, !dbg !114
  %cmp40 = icmp sge i64 %conv36, %sub.ptr.sub39, !dbg !115
  br i1 %cmp40, label %if.then45, label %lor.lhs.false42, !dbg !116

lor.lhs.false42:                                  ; preds = %if.then34
  %33 = load i32, ptr %j, align 4, !dbg !117
  %34 = load i32, ptr %space.addr, align 4, !dbg !118
  %cmp43 = icmp sgt i32 %33, %34, !dbg !119
  br i1 %cmp43, label %if.then45, label %if.end46, !dbg !116

if.then45:                                        ; preds = %lor.lhs.false42, %if.then34
  store i32 -1, ptr %retval, align 4, !dbg !120
  br label %return, !dbg !120

if.end46:                                         ; preds = %lor.lhs.false42
  br label %while.cond, !dbg !121

while.cond:                                       ; preds = %while.body, %if.end46
  %35 = load i32, ptr %j, align 4, !dbg !122
  %dec = add nsw i32 %35, -1, !dbg !122
  store i32 %dec, ptr %j, align 4, !dbg !122
  %tobool47 = icmp ne i32 %dec, 0, !dbg !121
  br i1 %tobool47, label %while.body, label %while.end, !dbg !121

while.body:                                       ; preds = %while.cond
  %36 = load ptr, ptr %p, align 8, !dbg !123
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %36, i32 1, !dbg !123
  store ptr %incdec.ptr, ptr %p, align 8, !dbg !123
  %37 = load i8, ptr %incdec.ptr, align 1, !dbg !124
  %38 = load ptr, ptr %dest.addr, align 8, !dbg !125
  %incdec.ptr48 = getelementptr inbounds nuw i8, ptr %38, i32 1, !dbg !125
  store ptr %incdec.ptr48, ptr %dest.addr, align 8, !dbg !125
  store i8 %37, ptr %38, align 1, !dbg !126
  br label %while.cond, !dbg !121, !llvm.loop !127

while.end:                                        ; preds = %while.cond
  %39 = load ptr, ptr %p, align 8, !dbg !130
  %incdec.ptr49 = getelementptr inbounds nuw i8, ptr %39, i32 1, !dbg !130
  store ptr %incdec.ptr49, ptr %p, align 8, !dbg !130
  %40 = load i8, ptr %incdec.ptr49, align 1, !dbg !131
  %conv50 = zext i8 %40 to i32, !dbg !131
  %tobool51 = icmp ne i32 %conv50, 0, !dbg !131
  %41 = zext i1 %tobool51 to i64, !dbg !131
  %cond = select i1 %tobool51, i32 46, i32 0, !dbg !131
  %conv52 = trunc i32 %cond to i8, !dbg !131
  %42 = load ptr, ptr %dest.addr, align 8, !dbg !132
  %incdec.ptr53 = getelementptr inbounds nuw i8, ptr %42, i32 1, !dbg !132
  store ptr %incdec.ptr53, ptr %dest.addr, align 8, !dbg !132
  store i8 %conv52, ptr %42, align 1, !dbg !133
  br label %if.end64, !dbg !134

if.else54:                                        ; preds = %if.else
  %43 = load i32, ptr %len, align 4, !dbg !135
  %cmp55 = icmp slt i32 %43, 0, !dbg !138
  br i1 %cmp55, label %if.then57, label %if.end63, !dbg !138

if.then57:                                        ; preds = %if.else54
  %44 = load ptr, ptr %p, align 8, !dbg !139
  %add.ptr58 = getelementptr inbounds i8, ptr %44, i64 1, !dbg !140
  %45 = load ptr, ptr %src, align 8, !dbg !141
  %sub.ptr.lhs.cast59 = ptrtoint ptr %add.ptr58 to i64, !dbg !142
  %sub.ptr.rhs.cast60 = ptrtoint ptr %45 to i64, !dbg !142
  %sub.ptr.sub61 = sub i64 %sub.ptr.lhs.cast59, %sub.ptr.rhs.cast60, !dbg !142
  %conv62 = trunc i64 %sub.ptr.sub61 to i32, !dbg !139
  store i32 %conv62, ptr %len, align 4, !dbg !143
  br label %if.end63, !dbg !144

if.end63:                                         ; preds = %if.then57, %if.else54
  %46 = load i32, ptr %len, align 4, !dbg !145
  store i32 %46, ptr %retval, align 4, !dbg !146
  br label %return, !dbg !146

if.end64:                                         ; preds = %while.end
  br label %if.end65

if.end65:                                         ; preds = %if.end64, %if.end30
  br label %for.cond, !dbg !147, !llvm.loop !148

return:                                           ; preds = %if.end63, %if.then45, %if.then29, %if.then11, %if.then4
  %47 = load i32, ptr %retval, align 4, !dbg !151
  ret i32 %47, !dbg !151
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
!8 = !DIFile(filename: "dn_expand_a.c", directory: ".", checksumkind: CSK_MD5, checksum: "2a0ab7024bbf37abcdda86f382869c75")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "__dn_expand", scope: !8, file: !8, line: 3, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !19)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !13, !13, !17, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !16)
!16 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!17 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !18, size: 64)
!18 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!19 = !{}
!20 = !DILocalVariable(name: "base", arg: 1, scope: !10, file: !8, line: 3, type: !14)
!21 = !DILocation(line: 3, column: 38, scope: !10)
!22 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 3, type: !13)
!23 = !DILocation(line: 3, column: 48, scope: !10)
!24 = !DILocalVariable(name: "off", arg: 3, scope: !10, file: !8, line: 3, type: !13)
!25 = !DILocation(line: 3, column: 55, scope: !10)
!26 = !DILocalVariable(name: "dest", arg: 4, scope: !10, file: !8, line: 3, type: !17)
!27 = !DILocation(line: 3, column: 66, scope: !10)
!28 = !DILocalVariable(name: "space", arg: 5, scope: !10, file: !8, line: 3, type: !13)
!29 = !DILocation(line: 3, column: 76, scope: !10)
!30 = !DILocalVariable(name: "end", scope: !10, file: !8, line: 5, type: !14)
!31 = !DILocation(line: 5, column: 23, scope: !10)
!32 = !DILocation(line: 5, column: 29, scope: !10)
!33 = !DILocation(line: 5, column: 36, scope: !10)
!34 = !DILocation(line: 5, column: 34, scope: !10)
!35 = !DILocalVariable(name: "src", scope: !10, file: !8, line: 5, type: !14)
!36 = !DILocation(line: 5, column: 40, scope: !10)
!37 = !DILocation(line: 5, column: 46, scope: !10)
!38 = !DILocation(line: 5, column: 53, scope: !10)
!39 = !DILocation(line: 5, column: 51, scope: !10)
!40 = !DILocalVariable(name: "p", scope: !10, file: !8, line: 6, type: !14)
!41 = !DILocation(line: 6, column: 23, scope: !10)
!42 = !DILocation(line: 6, column: 27, scope: !10)
!43 = !DILocalVariable(name: "len", scope: !10, file: !8, line: 7, type: !13)
!44 = !DILocation(line: 7, column: 6, scope: !10)
!45 = !DILocalVariable(name: "j", scope: !10, file: !8, line: 7, type: !13)
!46 = !DILocation(line: 7, column: 16, scope: !10)
!47 = !DILocation(line: 8, column: 6, scope: !48)
!48 = distinct !DILexicalBlock(scope: !10, file: !8, line: 8, column: 6)
!49 = !DILocation(line: 8, column: 12, scope: !48)
!50 = !DILocation(line: 8, column: 25, scope: !48)
!51 = !DILocation(line: 8, column: 19, scope: !48)
!52 = !DILocation(line: 9, column: 6, scope: !53)
!53 = distinct !DILexicalBlock(scope: !10, file: !8, line: 9, column: 6)
!54 = !DILocation(line: 9, column: 9, scope: !53)
!55 = !DILocation(line: 9, column: 7, scope: !53)
!56 = !DILocation(line: 9, column: 13, scope: !53)
!57 = !DILocation(line: 9, column: 18, scope: !53)
!58 = !DILocation(line: 9, column: 17, scope: !53)
!59 = !DILocation(line: 9, column: 21, scope: !53)
!60 = !DILocation(line: 10, column: 2, scope: !10)
!61 = !DILocation(line: 11, column: 8, scope: !62)
!62 = distinct !DILexicalBlock(scope: !63, file: !8, line: 11, column: 7)
!63 = distinct !DILexicalBlock(scope: !64, file: !8, line: 10, column: 11)
!64 = distinct !DILexicalBlock(scope: !65, file: !8, line: 10, column: 2)
!65 = distinct !DILexicalBlock(scope: !10, file: !8, line: 10, column: 2)
!66 = !DILocation(line: 11, column: 7, scope: !62)
!67 = !DILocation(line: 11, column: 10, scope: !62)
!68 = !DILocation(line: 12, column: 8, scope: !69)
!69 = distinct !DILexicalBlock(scope: !70, file: !8, line: 12, column: 8)
!70 = distinct !DILexicalBlock(scope: !62, file: !8, line: 11, column: 18)
!71 = !DILocation(line: 12, column: 9, scope: !69)
!72 = !DILocation(line: 12, column: 13, scope: !69)
!73 = !DILocation(line: 12, column: 11, scope: !69)
!74 = !DILocation(line: 12, column: 18, scope: !69)
!75 = !DILocation(line: 13, column: 10, scope: !70)
!76 = !DILocation(line: 13, column: 15, scope: !70)
!77 = !DILocation(line: 13, column: 23, scope: !70)
!78 = !DILocation(line: 13, column: 31, scope: !70)
!79 = !DILocation(line: 13, column: 29, scope: !70)
!80 = !DILocation(line: 13, column: 6, scope: !70)
!81 = !DILocation(line: 14, column: 8, scope: !82)
!82 = distinct !DILexicalBlock(scope: !70, file: !8, line: 14, column: 8)
!83 = !DILocation(line: 14, column: 12, scope: !82)
!84 = !DILocation(line: 14, column: 23, scope: !82)
!85 = !DILocation(line: 14, column: 24, scope: !82)
!86 = !DILocation(line: 14, column: 27, scope: !82)
!87 = !DILocation(line: 14, column: 26, scope: !82)
!88 = !DILocation(line: 14, column: 21, scope: !82)
!89 = !DILocation(line: 14, column: 17, scope: !82)
!90 = !DILocation(line: 15, column: 8, scope: !91)
!91 = distinct !DILexicalBlock(scope: !70, file: !8, line: 15, column: 8)
!92 = !DILocation(line: 15, column: 13, scope: !91)
!93 = !DILocation(line: 15, column: 17, scope: !91)
!94 = !DILocation(line: 15, column: 16, scope: !91)
!95 = !DILocation(line: 15, column: 10, scope: !91)
!96 = !DILocation(line: 15, column: 23, scope: !91)
!97 = !DILocation(line: 16, column: 8, scope: !70)
!98 = !DILocation(line: 16, column: 13, scope: !70)
!99 = !DILocation(line: 16, column: 12, scope: !70)
!100 = !DILocation(line: 16, column: 6, scope: !70)
!101 = !DILocation(line: 17, column: 3, scope: !70)
!102 = !DILocation(line: 17, column: 15, scope: !103)
!103 = distinct !DILexicalBlock(scope: !62, file: !8, line: 17, column: 14)
!104 = !DILocation(line: 17, column: 14, scope: !103)
!105 = !DILocation(line: 18, column: 9, scope: !106)
!106 = distinct !DILexicalBlock(scope: !103, file: !8, line: 17, column: 18)
!107 = !DILocation(line: 18, column: 8, scope: !106)
!108 = !DILocation(line: 18, column: 10, scope: !106)
!109 = !DILocation(line: 18, column: 6, scope: !106)
!110 = !DILocation(line: 19, column: 8, scope: !111)
!111 = distinct !DILexicalBlock(scope: !106, file: !8, line: 19, column: 8)
!112 = !DILocation(line: 19, column: 11, scope: !111)
!113 = !DILocation(line: 19, column: 15, scope: !111)
!114 = !DILocation(line: 19, column: 14, scope: !111)
!115 = !DILocation(line: 19, column: 9, scope: !111)
!116 = !DILocation(line: 19, column: 17, scope: !111)
!117 = !DILocation(line: 19, column: 20, scope: !111)
!118 = !DILocation(line: 19, column: 22, scope: !111)
!119 = !DILocation(line: 19, column: 21, scope: !111)
!120 = !DILocation(line: 19, column: 29, scope: !111)
!121 = !DILocation(line: 20, column: 4, scope: !106)
!122 = !DILocation(line: 20, column: 11, scope: !106)
!123 = !DILocation(line: 20, column: 27, scope: !106)
!124 = !DILocation(line: 20, column: 26, scope: !106)
!125 = !DILocation(line: 20, column: 21, scope: !106)
!126 = !DILocation(line: 20, column: 24, scope: !106)
!127 = distinct !{!127, !121, !128, !129}
!128 = !DILocation(line: 20, column: 29, scope: !106)
!129 = !{!"llvm.loop.mustprogress"}
!130 = !DILocation(line: 21, column: 15, scope: !106)
!131 = !DILocation(line: 21, column: 14, scope: !106)
!132 = !DILocation(line: 21, column: 9, scope: !106)
!133 = !DILocation(line: 21, column: 12, scope: !106)
!134 = !DILocation(line: 22, column: 3, scope: !106)
!135 = !DILocation(line: 23, column: 8, scope: !136)
!136 = distinct !DILexicalBlock(scope: !137, file: !8, line: 23, column: 8)
!137 = distinct !DILexicalBlock(scope: !103, file: !8, line: 22, column: 10)
!138 = !DILocation(line: 23, column: 12, scope: !136)
!139 = !DILocation(line: 23, column: 23, scope: !136)
!140 = !DILocation(line: 23, column: 24, scope: !136)
!141 = !DILocation(line: 23, column: 27, scope: !136)
!142 = !DILocation(line: 23, column: 26, scope: !136)
!143 = !DILocation(line: 23, column: 21, scope: !136)
!144 = !DILocation(line: 23, column: 17, scope: !136)
!145 = !DILocation(line: 24, column: 11, scope: !137)
!146 = !DILocation(line: 24, column: 4, scope: !137)
!147 = !DILocation(line: 10, column: 2, scope: !64)
!148 = distinct !{!148, !149, !150}
!149 = !DILocation(line: 10, column: 2, scope: !65)
!150 = !DILocation(line: 26, column: 2, scope: !65)
!151 = !DILocation(line: 27, column: 1, scope: !10)
