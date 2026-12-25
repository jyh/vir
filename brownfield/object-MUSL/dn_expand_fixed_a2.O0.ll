; ModuleID = 'dn_expand_fixed_a2.c'
source_filename = "dn_expand_fixed_a2.c"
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
  %dend = alloca ptr, align 8
  %len = alloca i32, align 4
  %i = alloca i32, align 4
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
    #dbg_declare(ptr %dend, !43, !DIExpression(), !44)
  %5 = load ptr, ptr %dest.addr, align 8, !dbg !45
  %6 = load i32, ptr %space.addr, align 4, !dbg !46
  %cmp = icmp sgt i32 %6, 254, !dbg !47
  br i1 %cmp, label %cond.true, label %cond.false, !dbg !46

cond.true:                                        ; preds = %entry
  br label %cond.end, !dbg !46

cond.false:                                       ; preds = %entry
  %7 = load i32, ptr %space.addr, align 4, !dbg !48
  br label %cond.end, !dbg !46

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ 254, %cond.true ], [ %7, %cond.false ], !dbg !46
  %idx.ext3 = sext i32 %cond to i64, !dbg !49
  %add.ptr4 = getelementptr inbounds i8, ptr %5, i64 %idx.ext3, !dbg !49
  store ptr %add.ptr4, ptr %dend, align 8, !dbg !44
    #dbg_declare(ptr %len, !50, !DIExpression(), !51)
  store i32 -1, ptr %len, align 4, !dbg !51
    #dbg_declare(ptr %i, !52, !DIExpression(), !53)
    #dbg_declare(ptr %j, !54, !DIExpression(), !55)
  %8 = load ptr, ptr %p, align 8, !dbg !56
  %9 = load ptr, ptr %base.addr, align 8, !dbg !58
  %sub.ptr.lhs.cast = ptrtoint ptr %8 to i64, !dbg !59
  %sub.ptr.rhs.cast = ptrtoint ptr %9 to i64, !dbg !59
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !59
  %10 = load i32, ptr %n.addr, align 4, !dbg !60
  %conv = sext i32 %10 to i64, !dbg !60
  %cmp5 = icmp eq i64 %sub.ptr.sub, %conv, !dbg !61
  br i1 %cmp5, label %if.then, label %lor.lhs.false, !dbg !62

lor.lhs.false:                                    ; preds = %cond.end
  %11 = load ptr, ptr %p, align 8, !dbg !63
  %12 = load i8, ptr %11, align 1, !dbg !64
  %tobool = icmp ne i8 %12, 0, !dbg !64
  br i1 %tobool, label %if.end, label %if.then, !dbg !62

if.then:                                          ; preds = %lor.lhs.false, %cond.end
  store i32 -1, ptr %retval, align 4, !dbg !65
  br label %return, !dbg !65

if.end:                                           ; preds = %lor.lhs.false
  store i32 0, ptr %i, align 4, !dbg !66
  br label %for.cond, !dbg !68

for.cond:                                         ; preds = %for.inc, %if.end
  %13 = load i32, ptr %i, align 4, !dbg !69
  %conv7 = sext i32 %13 to i64, !dbg !69
  %14 = load ptr, ptr %end, align 8, !dbg !71
  %15 = load ptr, ptr %base.addr, align 8, !dbg !72
  %sub.ptr.lhs.cast8 = ptrtoint ptr %14 to i64, !dbg !73
  %sub.ptr.rhs.cast9 = ptrtoint ptr %15 to i64, !dbg !73
  %sub.ptr.sub10 = sub i64 %sub.ptr.lhs.cast8, %sub.ptr.rhs.cast9, !dbg !73
  %cmp11 = icmp slt i64 %conv7, %sub.ptr.sub10, !dbg !74
  br i1 %cmp11, label %for.body, label %for.end, !dbg !75

for.body:                                         ; preds = %for.cond
  %16 = load ptr, ptr %p, align 8, !dbg !76
  %17 = load i8, ptr %16, align 1, !dbg !79
  %conv13 = zext i8 %17 to i32, !dbg !79
  %and = and i32 %conv13, 192, !dbg !80
  %tobool14 = icmp ne i32 %and, 0, !dbg !80
  br i1 %tobool14, label %if.then15, label %if.else, !dbg !80

if.then15:                                        ; preds = %for.body
  %18 = load ptr, ptr %p, align 8, !dbg !81
  %add.ptr16 = getelementptr inbounds i8, ptr %18, i64 1, !dbg !84
  %19 = load ptr, ptr %base.addr, align 8, !dbg !85
  %sub.ptr.lhs.cast17 = ptrtoint ptr %add.ptr16 to i64, !dbg !86
  %sub.ptr.rhs.cast18 = ptrtoint ptr %19 to i64, !dbg !86
  %sub.ptr.sub19 = sub i64 %sub.ptr.lhs.cast17, %sub.ptr.rhs.cast18, !dbg !86
  %20 = load i32, ptr %n.addr, align 4, !dbg !87
  %conv20 = sext i32 %20 to i64, !dbg !87
  %cmp21 = icmp eq i64 %sub.ptr.sub19, %conv20, !dbg !88
  br i1 %cmp21, label %if.then23, label %if.end24, !dbg !88

if.then23:                                        ; preds = %if.then15
  store i32 -1, ptr %retval, align 4, !dbg !89
  br label %return, !dbg !89

if.end24:                                         ; preds = %if.then15
  %21 = load ptr, ptr %p, align 8, !dbg !90
  %arrayidx = getelementptr inbounds i8, ptr %21, i64 0, !dbg !90
  %22 = load i8, ptr %arrayidx, align 1, !dbg !90
  %conv25 = zext i8 %22 to i32, !dbg !90
  %and26 = and i32 %conv25, 63, !dbg !91
  %shl = shl i32 %and26, 8, !dbg !92
  %23 = load ptr, ptr %p, align 8, !dbg !93
  %arrayidx27 = getelementptr inbounds i8, ptr %23, i64 1, !dbg !93
  %24 = load i8, ptr %arrayidx27, align 1, !dbg !93
  %conv28 = zext i8 %24 to i32, !dbg !93
  %or = or i32 %shl, %conv28, !dbg !94
  store i32 %or, ptr %j, align 4, !dbg !95
  %25 = load i32, ptr %len, align 4, !dbg !96
  %cmp29 = icmp slt i32 %25, 0, !dbg !98
  br i1 %cmp29, label %if.then31, label %if.end37, !dbg !98

if.then31:                                        ; preds = %if.end24
  %26 = load ptr, ptr %p, align 8, !dbg !99
  %add.ptr32 = getelementptr inbounds i8, ptr %26, i64 2, !dbg !100
  %27 = load ptr, ptr %src, align 8, !dbg !101
  %sub.ptr.lhs.cast33 = ptrtoint ptr %add.ptr32 to i64, !dbg !102
  %sub.ptr.rhs.cast34 = ptrtoint ptr %27 to i64, !dbg !102
  %sub.ptr.sub35 = sub i64 %sub.ptr.lhs.cast33, %sub.ptr.rhs.cast34, !dbg !102
  %conv36 = trunc i64 %sub.ptr.sub35 to i32, !dbg !99
  store i32 %conv36, ptr %len, align 4, !dbg !103
  br label %if.end37, !dbg !104

if.end37:                                         ; preds = %if.then31, %if.end24
  %28 = load i32, ptr %j, align 4, !dbg !105
  %conv38 = sext i32 %28 to i64, !dbg !105
  %29 = load ptr, ptr %end, align 8, !dbg !107
  %30 = load ptr, ptr %base.addr, align 8, !dbg !108
  %sub.ptr.lhs.cast39 = ptrtoint ptr %29 to i64, !dbg !109
  %sub.ptr.rhs.cast40 = ptrtoint ptr %30 to i64, !dbg !109
  %sub.ptr.sub41 = sub i64 %sub.ptr.lhs.cast39, %sub.ptr.rhs.cast40, !dbg !109
  %cmp42 = icmp sge i64 %conv38, %sub.ptr.sub41, !dbg !110
  br i1 %cmp42, label %if.then44, label %if.end45, !dbg !110

if.then44:                                        ; preds = %if.end37
  store i32 -1, ptr %retval, align 4, !dbg !111
  br label %return, !dbg !111

if.end45:                                         ; preds = %if.end37
  %31 = load ptr, ptr %base.addr, align 8, !dbg !112
  %32 = load i32, ptr %j, align 4, !dbg !113
  %idx.ext46 = sext i32 %32 to i64, !dbg !114
  %add.ptr47 = getelementptr inbounds i8, ptr %31, i64 %idx.ext46, !dbg !114
  store ptr %add.ptr47, ptr %p, align 8, !dbg !115
  br label %if.end85, !dbg !116

if.else:                                          ; preds = %for.body
  %33 = load ptr, ptr %p, align 8, !dbg !117
  %34 = load i8, ptr %33, align 1, !dbg !119
  %tobool48 = icmp ne i8 %34, 0, !dbg !119
  br i1 %tobool48, label %if.then49, label %if.else74, !dbg !119

if.then49:                                        ; preds = %if.else
  %35 = load ptr, ptr %p, align 8, !dbg !120
  %36 = load i8, ptr %35, align 1, !dbg !122
  %conv50 = zext i8 %36 to i32, !dbg !122
  %add = add nsw i32 %conv50, 1, !dbg !123
  store i32 %add, ptr %j, align 4, !dbg !124
  %37 = load i32, ptr %j, align 4, !dbg !125
  %conv51 = sext i32 %37 to i64, !dbg !125
  %38 = load ptr, ptr %end, align 8, !dbg !127
  %39 = load ptr, ptr %p, align 8, !dbg !128
  %sub.ptr.lhs.cast52 = ptrtoint ptr %38 to i64, !dbg !129
  %sub.ptr.rhs.cast53 = ptrtoint ptr %39 to i64, !dbg !129
  %sub.ptr.sub54 = sub i64 %sub.ptr.lhs.cast52, %sub.ptr.rhs.cast53, !dbg !129
  %cmp55 = icmp sge i64 %conv51, %sub.ptr.sub54, !dbg !130
  br i1 %cmp55, label %if.then64, label %lor.lhs.false57, !dbg !131

lor.lhs.false57:                                  ; preds = %if.then49
  %40 = load i32, ptr %j, align 4, !dbg !132
  %conv58 = sext i32 %40 to i64, !dbg !132
  %41 = load ptr, ptr %dend, align 8, !dbg !133
  %42 = load ptr, ptr %dest.addr, align 8, !dbg !134
  %sub.ptr.lhs.cast59 = ptrtoint ptr %41 to i64, !dbg !135
  %sub.ptr.rhs.cast60 = ptrtoint ptr %42 to i64, !dbg !135
  %sub.ptr.sub61 = sub i64 %sub.ptr.lhs.cast59, %sub.ptr.rhs.cast60, !dbg !135
  %cmp62 = icmp sgt i64 %conv58, %sub.ptr.sub61, !dbg !136
  br i1 %cmp62, label %if.then64, label %if.end65, !dbg !131

if.then64:                                        ; preds = %lor.lhs.false57, %if.then49
  store i32 -1, ptr %retval, align 4, !dbg !137
  br label %return, !dbg !137

if.end65:                                         ; preds = %lor.lhs.false57
  br label %while.cond, !dbg !138

while.cond:                                       ; preds = %while.body, %if.end65
  %43 = load i32, ptr %j, align 4, !dbg !139
  %dec = add nsw i32 %43, -1, !dbg !139
  store i32 %dec, ptr %j, align 4, !dbg !139
  %tobool66 = icmp ne i32 %dec, 0, !dbg !138
  br i1 %tobool66, label %while.body, label %while.end, !dbg !138

while.body:                                       ; preds = %while.cond
  %44 = load ptr, ptr %p, align 8, !dbg !140
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %44, i32 1, !dbg !140
  store ptr %incdec.ptr, ptr %p, align 8, !dbg !140
  %45 = load i8, ptr %incdec.ptr, align 1, !dbg !141
  %46 = load ptr, ptr %dest.addr, align 8, !dbg !142
  %incdec.ptr67 = getelementptr inbounds nuw i8, ptr %46, i32 1, !dbg !142
  store ptr %incdec.ptr67, ptr %dest.addr, align 8, !dbg !142
  store i8 %45, ptr %46, align 1, !dbg !143
  br label %while.cond, !dbg !138, !llvm.loop !144

while.end:                                        ; preds = %while.cond
  %47 = load ptr, ptr %p, align 8, !dbg !147
  %incdec.ptr68 = getelementptr inbounds nuw i8, ptr %47, i32 1, !dbg !147
  store ptr %incdec.ptr68, ptr %p, align 8, !dbg !147
  %48 = load i8, ptr %incdec.ptr68, align 1, !dbg !148
  %conv69 = zext i8 %48 to i32, !dbg !148
  %tobool70 = icmp ne i32 %conv69, 0, !dbg !148
  %49 = zext i1 %tobool70 to i64, !dbg !148
  %cond71 = select i1 %tobool70, i32 46, i32 0, !dbg !148
  %conv72 = trunc i32 %cond71 to i8, !dbg !148
  %50 = load ptr, ptr %dest.addr, align 8, !dbg !149
  %incdec.ptr73 = getelementptr inbounds nuw i8, ptr %50, i32 1, !dbg !149
  store ptr %incdec.ptr73, ptr %dest.addr, align 8, !dbg !149
  store i8 %conv72, ptr %50, align 1, !dbg !150
  br label %if.end84, !dbg !151

if.else74:                                        ; preds = %if.else
  %51 = load i32, ptr %len, align 4, !dbg !152
  %cmp75 = icmp slt i32 %51, 0, !dbg !155
  br i1 %cmp75, label %if.then77, label %if.end83, !dbg !155

if.then77:                                        ; preds = %if.else74
  %52 = load ptr, ptr %p, align 8, !dbg !156
  %add.ptr78 = getelementptr inbounds i8, ptr %52, i64 1, !dbg !157
  %53 = load ptr, ptr %src, align 8, !dbg !158
  %sub.ptr.lhs.cast79 = ptrtoint ptr %add.ptr78 to i64, !dbg !159
  %sub.ptr.rhs.cast80 = ptrtoint ptr %53 to i64, !dbg !159
  %sub.ptr.sub81 = sub i64 %sub.ptr.lhs.cast79, %sub.ptr.rhs.cast80, !dbg !159
  %conv82 = trunc i64 %sub.ptr.sub81 to i32, !dbg !156
  store i32 %conv82, ptr %len, align 4, !dbg !160
  br label %if.end83, !dbg !161

if.end83:                                         ; preds = %if.then77, %if.else74
  %54 = load i32, ptr %len, align 4, !dbg !162
  store i32 %54, ptr %retval, align 4, !dbg !163
  br label %return, !dbg !163

if.end84:                                         ; preds = %while.end
  br label %if.end85

if.end85:                                         ; preds = %if.end84, %if.end45
  br label %for.inc, !dbg !164

for.inc:                                          ; preds = %if.end85
  %55 = load i32, ptr %i, align 4, !dbg !165
  %add86 = add nsw i32 %55, 2, !dbg !165
  store i32 %add86, ptr %i, align 4, !dbg !165
  br label %for.cond, !dbg !166, !llvm.loop !167

for.end:                                          ; preds = %for.cond
  store i32 -1, ptr %retval, align 4, !dbg !169
  br label %return, !dbg !169

return:                                           ; preds = %for.end, %if.end83, %if.then64, %if.then44, %if.then23, %if.then
  %56 = load i32, ptr %retval, align 4, !dbg !170
  ret i32 %56, !dbg !170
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
!8 = !DIFile(filename: "dn_expand_fixed_a2.c", directory: ".", checksumkind: CSK_MD5, checksum: "de49e926e76de4cc2d708f2a71c1de8a")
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
!43 = !DILocalVariable(name: "dend", scope: !10, file: !8, line: 7, type: !17)
!44 = !DILocation(line: 7, column: 8, scope: !10)
!45 = !DILocation(line: 7, column: 15, scope: !10)
!46 = !DILocation(line: 7, column: 23, scope: !10)
!47 = !DILocation(line: 7, column: 29, scope: !10)
!48 = !DILocation(line: 7, column: 43, scope: !10)
!49 = !DILocation(line: 7, column: 20, scope: !10)
!50 = !DILocalVariable(name: "len", scope: !10, file: !8, line: 8, type: !13)
!51 = !DILocation(line: 8, column: 6, scope: !10)
!52 = !DILocalVariable(name: "i", scope: !10, file: !8, line: 8, type: !13)
!53 = !DILocation(line: 8, column: 16, scope: !10)
!54 = !DILocalVariable(name: "j", scope: !10, file: !8, line: 8, type: !13)
!55 = !DILocation(line: 8, column: 19, scope: !10)
!56 = !DILocation(line: 9, column: 6, scope: !57)
!57 = distinct !DILexicalBlock(scope: !10, file: !8, line: 9, column: 6)
!58 = !DILocation(line: 9, column: 8, scope: !57)
!59 = !DILocation(line: 9, column: 7, scope: !57)
!60 = !DILocation(line: 9, column: 14, scope: !57)
!61 = !DILocation(line: 9, column: 12, scope: !57)
!62 = !DILocation(line: 9, column: 16, scope: !57)
!63 = !DILocation(line: 9, column: 21, scope: !57)
!64 = !DILocation(line: 9, column: 20, scope: !57)
!65 = !DILocation(line: 9, column: 24, scope: !57)
!66 = !DILocation(line: 11, column: 8, scope: !67)
!67 = distinct !DILexicalBlock(scope: !10, file: !8, line: 11, column: 2)
!68 = !DILocation(line: 11, column: 7, scope: !67)
!69 = !DILocation(line: 11, column: 12, scope: !70)
!70 = distinct !DILexicalBlock(scope: !67, file: !8, line: 11, column: 2)
!71 = !DILocation(line: 11, column: 16, scope: !70)
!72 = !DILocation(line: 11, column: 20, scope: !70)
!73 = !DILocation(line: 11, column: 19, scope: !70)
!74 = !DILocation(line: 11, column: 14, scope: !70)
!75 = !DILocation(line: 11, column: 2, scope: !67)
!76 = !DILocation(line: 12, column: 8, scope: !77)
!77 = distinct !DILexicalBlock(scope: !78, file: !8, line: 12, column: 7)
!78 = distinct !DILexicalBlock(scope: !70, file: !8, line: 11, column: 32)
!79 = !DILocation(line: 12, column: 7, scope: !77)
!80 = !DILocation(line: 12, column: 10, scope: !77)
!81 = !DILocation(line: 13, column: 8, scope: !82)
!82 = distinct !DILexicalBlock(scope: !83, file: !8, line: 13, column: 8)
!83 = distinct !DILexicalBlock(scope: !77, file: !8, line: 12, column: 18)
!84 = !DILocation(line: 13, column: 9, scope: !82)
!85 = !DILocation(line: 13, column: 12, scope: !82)
!86 = !DILocation(line: 13, column: 11, scope: !82)
!87 = !DILocation(line: 13, column: 18, scope: !82)
!88 = !DILocation(line: 13, column: 16, scope: !82)
!89 = !DILocation(line: 13, column: 21, scope: !82)
!90 = !DILocation(line: 14, column: 10, scope: !83)
!91 = !DILocation(line: 14, column: 15, scope: !83)
!92 = !DILocation(line: 14, column: 23, scope: !83)
!93 = !DILocation(line: 14, column: 31, scope: !83)
!94 = !DILocation(line: 14, column: 29, scope: !83)
!95 = !DILocation(line: 14, column: 6, scope: !83)
!96 = !DILocation(line: 15, column: 8, scope: !97)
!97 = distinct !DILexicalBlock(scope: !83, file: !8, line: 15, column: 8)
!98 = !DILocation(line: 15, column: 12, scope: !97)
!99 = !DILocation(line: 15, column: 23, scope: !97)
!100 = !DILocation(line: 15, column: 24, scope: !97)
!101 = !DILocation(line: 15, column: 27, scope: !97)
!102 = !DILocation(line: 15, column: 26, scope: !97)
!103 = !DILocation(line: 15, column: 21, scope: !97)
!104 = !DILocation(line: 15, column: 17, scope: !97)
!105 = !DILocation(line: 16, column: 8, scope: !106)
!106 = distinct !DILexicalBlock(scope: !83, file: !8, line: 16, column: 8)
!107 = !DILocation(line: 16, column: 13, scope: !106)
!108 = !DILocation(line: 16, column: 17, scope: !106)
!109 = !DILocation(line: 16, column: 16, scope: !106)
!110 = !DILocation(line: 16, column: 10, scope: !106)
!111 = !DILocation(line: 16, column: 23, scope: !106)
!112 = !DILocation(line: 17, column: 8, scope: !83)
!113 = !DILocation(line: 17, column: 13, scope: !83)
!114 = !DILocation(line: 17, column: 12, scope: !83)
!115 = !DILocation(line: 17, column: 6, scope: !83)
!116 = !DILocation(line: 18, column: 3, scope: !83)
!117 = !DILocation(line: 18, column: 15, scope: !118)
!118 = distinct !DILexicalBlock(scope: !77, file: !8, line: 18, column: 14)
!119 = !DILocation(line: 18, column: 14, scope: !118)
!120 = !DILocation(line: 19, column: 9, scope: !121)
!121 = distinct !DILexicalBlock(scope: !118, file: !8, line: 18, column: 18)
!122 = !DILocation(line: 19, column: 8, scope: !121)
!123 = !DILocation(line: 19, column: 10, scope: !121)
!124 = !DILocation(line: 19, column: 6, scope: !121)
!125 = !DILocation(line: 20, column: 8, scope: !126)
!126 = distinct !DILexicalBlock(scope: !121, file: !8, line: 20, column: 8)
!127 = !DILocation(line: 20, column: 11, scope: !126)
!128 = !DILocation(line: 20, column: 15, scope: !126)
!129 = !DILocation(line: 20, column: 14, scope: !126)
!130 = !DILocation(line: 20, column: 9, scope: !126)
!131 = !DILocation(line: 20, column: 17, scope: !126)
!132 = !DILocation(line: 20, column: 20, scope: !126)
!133 = !DILocation(line: 20, column: 22, scope: !126)
!134 = !DILocation(line: 20, column: 27, scope: !126)
!135 = !DILocation(line: 20, column: 26, scope: !126)
!136 = !DILocation(line: 20, column: 21, scope: !126)
!137 = !DILocation(line: 20, column: 33, scope: !126)
!138 = !DILocation(line: 21, column: 4, scope: !121)
!139 = !DILocation(line: 21, column: 11, scope: !121)
!140 = !DILocation(line: 21, column: 27, scope: !121)
!141 = !DILocation(line: 21, column: 26, scope: !121)
!142 = !DILocation(line: 21, column: 21, scope: !121)
!143 = !DILocation(line: 21, column: 24, scope: !121)
!144 = distinct !{!144, !138, !145, !146}
!145 = !DILocation(line: 21, column: 29, scope: !121)
!146 = !{!"llvm.loop.mustprogress"}
!147 = !DILocation(line: 22, column: 15, scope: !121)
!148 = !DILocation(line: 22, column: 14, scope: !121)
!149 = !DILocation(line: 22, column: 9, scope: !121)
!150 = !DILocation(line: 22, column: 12, scope: !121)
!151 = !DILocation(line: 23, column: 3, scope: !121)
!152 = !DILocation(line: 24, column: 8, scope: !153)
!153 = distinct !DILexicalBlock(scope: !154, file: !8, line: 24, column: 8)
!154 = distinct !DILexicalBlock(scope: !118, file: !8, line: 23, column: 10)
!155 = !DILocation(line: 24, column: 12, scope: !153)
!156 = !DILocation(line: 24, column: 23, scope: !153)
!157 = !DILocation(line: 24, column: 24, scope: !153)
!158 = !DILocation(line: 24, column: 27, scope: !153)
!159 = !DILocation(line: 24, column: 26, scope: !153)
!160 = !DILocation(line: 24, column: 21, scope: !153)
!161 = !DILocation(line: 24, column: 17, scope: !153)
!162 = !DILocation(line: 25, column: 11, scope: !154)
!163 = !DILocation(line: 25, column: 4, scope: !154)
!164 = !DILocation(line: 27, column: 2, scope: !78)
!165 = !DILocation(line: 11, column: 27, scope: !70)
!166 = !DILocation(line: 11, column: 2, scope: !70)
!167 = distinct !{!167, !75, !168, !146}
!168 = !DILocation(line: 27, column: 2, scope: !67)
!169 = !DILocation(line: 28, column: 2, scope: !10)
!170 = !DILocation(line: 29, column: 1, scope: !10)
