; ModuleID = 'dn_expand_fixed_a.c'
source_filename = "dn_expand_fixed_a.c"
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
  %9 = load ptr, ptr %end, align 8, !dbg !58
  %cmp5 = icmp eq ptr %8, %9, !dbg !59
  br i1 %cmp5, label %if.then, label %lor.lhs.false, !dbg !60

lor.lhs.false:                                    ; preds = %cond.end
  %10 = load ptr, ptr %p, align 8, !dbg !61
  %11 = load i8, ptr %10, align 1, !dbg !62
  %tobool = icmp ne i8 %11, 0, !dbg !62
  br i1 %tobool, label %if.end, label %if.then, !dbg !60

if.then:                                          ; preds = %lor.lhs.false, %cond.end
  store i32 -1, ptr %retval, align 4, !dbg !63
  br label %return, !dbg !63

if.end:                                           ; preds = %lor.lhs.false
  store i32 0, ptr %i, align 4, !dbg !64
  br label %for.cond, !dbg !66

for.cond:                                         ; preds = %for.inc, %if.end
  %12 = load i32, ptr %i, align 4, !dbg !67
  %conv = sext i32 %12 to i64, !dbg !67
  %13 = load ptr, ptr %end, align 8, !dbg !69
  %14 = load ptr, ptr %base.addr, align 8, !dbg !70
  %sub.ptr.lhs.cast = ptrtoint ptr %13 to i64, !dbg !71
  %sub.ptr.rhs.cast = ptrtoint ptr %14 to i64, !dbg !71
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !71
  %cmp6 = icmp slt i64 %conv, %sub.ptr.sub, !dbg !72
  br i1 %cmp6, label %for.body, label %for.end, !dbg !73

for.body:                                         ; preds = %for.cond
  %15 = load ptr, ptr %p, align 8, !dbg !74
  %16 = load i8, ptr %15, align 1, !dbg !77
  %conv8 = zext i8 %16 to i32, !dbg !77
  %and = and i32 %conv8, 192, !dbg !78
  %tobool9 = icmp ne i32 %and, 0, !dbg !78
  br i1 %tobool9, label %if.then10, label %if.else, !dbg !78

if.then10:                                        ; preds = %for.body
  %17 = load ptr, ptr %p, align 8, !dbg !79
  %add.ptr11 = getelementptr inbounds i8, ptr %17, i64 1, !dbg !82
  %18 = load ptr, ptr %end, align 8, !dbg !83
  %cmp12 = icmp eq ptr %add.ptr11, %18, !dbg !84
  br i1 %cmp12, label %if.then14, label %if.end15, !dbg !84

if.then14:                                        ; preds = %if.then10
  store i32 -1, ptr %retval, align 4, !dbg !85
  br label %return, !dbg !85

if.end15:                                         ; preds = %if.then10
  %19 = load ptr, ptr %p, align 8, !dbg !86
  %arrayidx = getelementptr inbounds i8, ptr %19, i64 0, !dbg !86
  %20 = load i8, ptr %arrayidx, align 1, !dbg !86
  %conv16 = zext i8 %20 to i32, !dbg !86
  %and17 = and i32 %conv16, 63, !dbg !87
  %shl = shl i32 %and17, 8, !dbg !88
  %21 = load ptr, ptr %p, align 8, !dbg !89
  %arrayidx18 = getelementptr inbounds i8, ptr %21, i64 1, !dbg !89
  %22 = load i8, ptr %arrayidx18, align 1, !dbg !89
  %conv19 = zext i8 %22 to i32, !dbg !89
  %or = or i32 %shl, %conv19, !dbg !90
  store i32 %or, ptr %j, align 4, !dbg !91
  %23 = load i32, ptr %len, align 4, !dbg !92
  %cmp20 = icmp slt i32 %23, 0, !dbg !94
  br i1 %cmp20, label %if.then22, label %if.end28, !dbg !94

if.then22:                                        ; preds = %if.end15
  %24 = load ptr, ptr %p, align 8, !dbg !95
  %add.ptr23 = getelementptr inbounds i8, ptr %24, i64 2, !dbg !96
  %25 = load ptr, ptr %src, align 8, !dbg !97
  %sub.ptr.lhs.cast24 = ptrtoint ptr %add.ptr23 to i64, !dbg !98
  %sub.ptr.rhs.cast25 = ptrtoint ptr %25 to i64, !dbg !98
  %sub.ptr.sub26 = sub i64 %sub.ptr.lhs.cast24, %sub.ptr.rhs.cast25, !dbg !98
  %conv27 = trunc i64 %sub.ptr.sub26 to i32, !dbg !95
  store i32 %conv27, ptr %len, align 4, !dbg !99
  br label %if.end28, !dbg !100

if.end28:                                         ; preds = %if.then22, %if.end15
  %26 = load i32, ptr %j, align 4, !dbg !101
  %conv29 = sext i32 %26 to i64, !dbg !101
  %27 = load ptr, ptr %end, align 8, !dbg !103
  %28 = load ptr, ptr %base.addr, align 8, !dbg !104
  %sub.ptr.lhs.cast30 = ptrtoint ptr %27 to i64, !dbg !105
  %sub.ptr.rhs.cast31 = ptrtoint ptr %28 to i64, !dbg !105
  %sub.ptr.sub32 = sub i64 %sub.ptr.lhs.cast30, %sub.ptr.rhs.cast31, !dbg !105
  %cmp33 = icmp sge i64 %conv29, %sub.ptr.sub32, !dbg !106
  br i1 %cmp33, label %if.then35, label %if.end36, !dbg !106

if.then35:                                        ; preds = %if.end28
  store i32 -1, ptr %retval, align 4, !dbg !107
  br label %return, !dbg !107

if.end36:                                         ; preds = %if.end28
  %29 = load ptr, ptr %base.addr, align 8, !dbg !108
  %30 = load i32, ptr %j, align 4, !dbg !109
  %idx.ext37 = sext i32 %30 to i64, !dbg !110
  %add.ptr38 = getelementptr inbounds i8, ptr %29, i64 %idx.ext37, !dbg !110
  store ptr %add.ptr38, ptr %p, align 8, !dbg !111
  br label %if.end76, !dbg !112

if.else:                                          ; preds = %for.body
  %31 = load ptr, ptr %p, align 8, !dbg !113
  %32 = load i8, ptr %31, align 1, !dbg !115
  %tobool39 = icmp ne i8 %32, 0, !dbg !115
  br i1 %tobool39, label %if.then40, label %if.else65, !dbg !115

if.then40:                                        ; preds = %if.else
  %33 = load ptr, ptr %p, align 8, !dbg !116
  %34 = load i8, ptr %33, align 1, !dbg !118
  %conv41 = zext i8 %34 to i32, !dbg !118
  %add = add nsw i32 %conv41, 1, !dbg !119
  store i32 %add, ptr %j, align 4, !dbg !120
  %35 = load i32, ptr %j, align 4, !dbg !121
  %conv42 = sext i32 %35 to i64, !dbg !121
  %36 = load ptr, ptr %end, align 8, !dbg !123
  %37 = load ptr, ptr %p, align 8, !dbg !124
  %sub.ptr.lhs.cast43 = ptrtoint ptr %36 to i64, !dbg !125
  %sub.ptr.rhs.cast44 = ptrtoint ptr %37 to i64, !dbg !125
  %sub.ptr.sub45 = sub i64 %sub.ptr.lhs.cast43, %sub.ptr.rhs.cast44, !dbg !125
  %cmp46 = icmp sge i64 %conv42, %sub.ptr.sub45, !dbg !126
  br i1 %cmp46, label %if.then55, label %lor.lhs.false48, !dbg !127

lor.lhs.false48:                                  ; preds = %if.then40
  %38 = load i32, ptr %j, align 4, !dbg !128
  %conv49 = sext i32 %38 to i64, !dbg !128
  %39 = load ptr, ptr %dend, align 8, !dbg !129
  %40 = load ptr, ptr %dest.addr, align 8, !dbg !130
  %sub.ptr.lhs.cast50 = ptrtoint ptr %39 to i64, !dbg !131
  %sub.ptr.rhs.cast51 = ptrtoint ptr %40 to i64, !dbg !131
  %sub.ptr.sub52 = sub i64 %sub.ptr.lhs.cast50, %sub.ptr.rhs.cast51, !dbg !131
  %cmp53 = icmp sgt i64 %conv49, %sub.ptr.sub52, !dbg !132
  br i1 %cmp53, label %if.then55, label %if.end56, !dbg !127

if.then55:                                        ; preds = %lor.lhs.false48, %if.then40
  store i32 -1, ptr %retval, align 4, !dbg !133
  br label %return, !dbg !133

if.end56:                                         ; preds = %lor.lhs.false48
  br label %while.cond, !dbg !134

while.cond:                                       ; preds = %while.body, %if.end56
  %41 = load i32, ptr %j, align 4, !dbg !135
  %dec = add nsw i32 %41, -1, !dbg !135
  store i32 %dec, ptr %j, align 4, !dbg !135
  %tobool57 = icmp ne i32 %dec, 0, !dbg !134
  br i1 %tobool57, label %while.body, label %while.end, !dbg !134

while.body:                                       ; preds = %while.cond
  %42 = load ptr, ptr %p, align 8, !dbg !136
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %42, i32 1, !dbg !136
  store ptr %incdec.ptr, ptr %p, align 8, !dbg !136
  %43 = load i8, ptr %incdec.ptr, align 1, !dbg !137
  %44 = load ptr, ptr %dest.addr, align 8, !dbg !138
  %incdec.ptr58 = getelementptr inbounds nuw i8, ptr %44, i32 1, !dbg !138
  store ptr %incdec.ptr58, ptr %dest.addr, align 8, !dbg !138
  store i8 %43, ptr %44, align 1, !dbg !139
  br label %while.cond, !dbg !134, !llvm.loop !140

while.end:                                        ; preds = %while.cond
  %45 = load ptr, ptr %p, align 8, !dbg !143
  %incdec.ptr59 = getelementptr inbounds nuw i8, ptr %45, i32 1, !dbg !143
  store ptr %incdec.ptr59, ptr %p, align 8, !dbg !143
  %46 = load i8, ptr %incdec.ptr59, align 1, !dbg !144
  %conv60 = zext i8 %46 to i32, !dbg !144
  %tobool61 = icmp ne i32 %conv60, 0, !dbg !144
  %47 = zext i1 %tobool61 to i64, !dbg !144
  %cond62 = select i1 %tobool61, i32 46, i32 0, !dbg !144
  %conv63 = trunc i32 %cond62 to i8, !dbg !144
  %48 = load ptr, ptr %dest.addr, align 8, !dbg !145
  %incdec.ptr64 = getelementptr inbounds nuw i8, ptr %48, i32 1, !dbg !145
  store ptr %incdec.ptr64, ptr %dest.addr, align 8, !dbg !145
  store i8 %conv63, ptr %48, align 1, !dbg !146
  br label %if.end75, !dbg !147

if.else65:                                        ; preds = %if.else
  %49 = load i32, ptr %len, align 4, !dbg !148
  %cmp66 = icmp slt i32 %49, 0, !dbg !151
  br i1 %cmp66, label %if.then68, label %if.end74, !dbg !151

if.then68:                                        ; preds = %if.else65
  %50 = load ptr, ptr %p, align 8, !dbg !152
  %add.ptr69 = getelementptr inbounds i8, ptr %50, i64 1, !dbg !153
  %51 = load ptr, ptr %src, align 8, !dbg !154
  %sub.ptr.lhs.cast70 = ptrtoint ptr %add.ptr69 to i64, !dbg !155
  %sub.ptr.rhs.cast71 = ptrtoint ptr %51 to i64, !dbg !155
  %sub.ptr.sub72 = sub i64 %sub.ptr.lhs.cast70, %sub.ptr.rhs.cast71, !dbg !155
  %conv73 = trunc i64 %sub.ptr.sub72 to i32, !dbg !152
  store i32 %conv73, ptr %len, align 4, !dbg !156
  br label %if.end74, !dbg !157

if.end74:                                         ; preds = %if.then68, %if.else65
  %52 = load i32, ptr %len, align 4, !dbg !158
  store i32 %52, ptr %retval, align 4, !dbg !159
  br label %return, !dbg !159

if.end75:                                         ; preds = %while.end
  br label %if.end76

if.end76:                                         ; preds = %if.end75, %if.end36
  br label %for.inc, !dbg !160

for.inc:                                          ; preds = %if.end76
  %53 = load i32, ptr %i, align 4, !dbg !161
  %add77 = add nsw i32 %53, 2, !dbg !161
  store i32 %add77, ptr %i, align 4, !dbg !161
  br label %for.cond, !dbg !162, !llvm.loop !163

for.end:                                          ; preds = %for.cond
  store i32 -1, ptr %retval, align 4, !dbg !165
  br label %return, !dbg !165

return:                                           ; preds = %for.end, %if.end74, %if.then55, %if.then35, %if.then14, %if.then
  %54 = load i32, ptr %retval, align 4, !dbg !166
  ret i32 %54, !dbg !166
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
!8 = !DIFile(filename: "dn_expand_fixed_a.c", directory: ".", checksumkind: CSK_MD5, checksum: "1c66e45903828ad33c64fe54ab90e266")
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
!58 = !DILocation(line: 9, column: 9, scope: !57)
!59 = !DILocation(line: 9, column: 7, scope: !57)
!60 = !DILocation(line: 9, column: 13, scope: !57)
!61 = !DILocation(line: 9, column: 18, scope: !57)
!62 = !DILocation(line: 9, column: 17, scope: !57)
!63 = !DILocation(line: 9, column: 21, scope: !57)
!64 = !DILocation(line: 11, column: 8, scope: !65)
!65 = distinct !DILexicalBlock(scope: !10, file: !8, line: 11, column: 2)
!66 = !DILocation(line: 11, column: 7, scope: !65)
!67 = !DILocation(line: 11, column: 12, scope: !68)
!68 = distinct !DILexicalBlock(scope: !65, file: !8, line: 11, column: 2)
!69 = !DILocation(line: 11, column: 16, scope: !68)
!70 = !DILocation(line: 11, column: 20, scope: !68)
!71 = !DILocation(line: 11, column: 19, scope: !68)
!72 = !DILocation(line: 11, column: 14, scope: !68)
!73 = !DILocation(line: 11, column: 2, scope: !65)
!74 = !DILocation(line: 12, column: 8, scope: !75)
!75 = distinct !DILexicalBlock(scope: !76, file: !8, line: 12, column: 7)
!76 = distinct !DILexicalBlock(scope: !68, file: !8, line: 11, column: 32)
!77 = !DILocation(line: 12, column: 7, scope: !75)
!78 = !DILocation(line: 12, column: 10, scope: !75)
!79 = !DILocation(line: 13, column: 8, scope: !80)
!80 = distinct !DILexicalBlock(scope: !81, file: !8, line: 13, column: 8)
!81 = distinct !DILexicalBlock(scope: !75, file: !8, line: 12, column: 18)
!82 = !DILocation(line: 13, column: 9, scope: !80)
!83 = !DILocation(line: 13, column: 13, scope: !80)
!84 = !DILocation(line: 13, column: 11, scope: !80)
!85 = !DILocation(line: 13, column: 18, scope: !80)
!86 = !DILocation(line: 14, column: 10, scope: !81)
!87 = !DILocation(line: 14, column: 15, scope: !81)
!88 = !DILocation(line: 14, column: 23, scope: !81)
!89 = !DILocation(line: 14, column: 31, scope: !81)
!90 = !DILocation(line: 14, column: 29, scope: !81)
!91 = !DILocation(line: 14, column: 6, scope: !81)
!92 = !DILocation(line: 15, column: 8, scope: !93)
!93 = distinct !DILexicalBlock(scope: !81, file: !8, line: 15, column: 8)
!94 = !DILocation(line: 15, column: 12, scope: !93)
!95 = !DILocation(line: 15, column: 23, scope: !93)
!96 = !DILocation(line: 15, column: 24, scope: !93)
!97 = !DILocation(line: 15, column: 27, scope: !93)
!98 = !DILocation(line: 15, column: 26, scope: !93)
!99 = !DILocation(line: 15, column: 21, scope: !93)
!100 = !DILocation(line: 15, column: 17, scope: !93)
!101 = !DILocation(line: 16, column: 8, scope: !102)
!102 = distinct !DILexicalBlock(scope: !81, file: !8, line: 16, column: 8)
!103 = !DILocation(line: 16, column: 13, scope: !102)
!104 = !DILocation(line: 16, column: 17, scope: !102)
!105 = !DILocation(line: 16, column: 16, scope: !102)
!106 = !DILocation(line: 16, column: 10, scope: !102)
!107 = !DILocation(line: 16, column: 23, scope: !102)
!108 = !DILocation(line: 17, column: 8, scope: !81)
!109 = !DILocation(line: 17, column: 13, scope: !81)
!110 = !DILocation(line: 17, column: 12, scope: !81)
!111 = !DILocation(line: 17, column: 6, scope: !81)
!112 = !DILocation(line: 18, column: 3, scope: !81)
!113 = !DILocation(line: 18, column: 15, scope: !114)
!114 = distinct !DILexicalBlock(scope: !75, file: !8, line: 18, column: 14)
!115 = !DILocation(line: 18, column: 14, scope: !114)
!116 = !DILocation(line: 19, column: 9, scope: !117)
!117 = distinct !DILexicalBlock(scope: !114, file: !8, line: 18, column: 18)
!118 = !DILocation(line: 19, column: 8, scope: !117)
!119 = !DILocation(line: 19, column: 10, scope: !117)
!120 = !DILocation(line: 19, column: 6, scope: !117)
!121 = !DILocation(line: 20, column: 8, scope: !122)
!122 = distinct !DILexicalBlock(scope: !117, file: !8, line: 20, column: 8)
!123 = !DILocation(line: 20, column: 11, scope: !122)
!124 = !DILocation(line: 20, column: 15, scope: !122)
!125 = !DILocation(line: 20, column: 14, scope: !122)
!126 = !DILocation(line: 20, column: 9, scope: !122)
!127 = !DILocation(line: 20, column: 17, scope: !122)
!128 = !DILocation(line: 20, column: 20, scope: !122)
!129 = !DILocation(line: 20, column: 22, scope: !122)
!130 = !DILocation(line: 20, column: 27, scope: !122)
!131 = !DILocation(line: 20, column: 26, scope: !122)
!132 = !DILocation(line: 20, column: 21, scope: !122)
!133 = !DILocation(line: 20, column: 33, scope: !122)
!134 = !DILocation(line: 21, column: 4, scope: !117)
!135 = !DILocation(line: 21, column: 11, scope: !117)
!136 = !DILocation(line: 21, column: 27, scope: !117)
!137 = !DILocation(line: 21, column: 26, scope: !117)
!138 = !DILocation(line: 21, column: 21, scope: !117)
!139 = !DILocation(line: 21, column: 24, scope: !117)
!140 = distinct !{!140, !134, !141, !142}
!141 = !DILocation(line: 21, column: 29, scope: !117)
!142 = !{!"llvm.loop.mustprogress"}
!143 = !DILocation(line: 22, column: 15, scope: !117)
!144 = !DILocation(line: 22, column: 14, scope: !117)
!145 = !DILocation(line: 22, column: 9, scope: !117)
!146 = !DILocation(line: 22, column: 12, scope: !117)
!147 = !DILocation(line: 23, column: 3, scope: !117)
!148 = !DILocation(line: 24, column: 8, scope: !149)
!149 = distinct !DILexicalBlock(scope: !150, file: !8, line: 24, column: 8)
!150 = distinct !DILexicalBlock(scope: !114, file: !8, line: 23, column: 10)
!151 = !DILocation(line: 24, column: 12, scope: !149)
!152 = !DILocation(line: 24, column: 23, scope: !149)
!153 = !DILocation(line: 24, column: 24, scope: !149)
!154 = !DILocation(line: 24, column: 27, scope: !149)
!155 = !DILocation(line: 24, column: 26, scope: !149)
!156 = !DILocation(line: 24, column: 21, scope: !149)
!157 = !DILocation(line: 24, column: 17, scope: !149)
!158 = !DILocation(line: 25, column: 11, scope: !150)
!159 = !DILocation(line: 25, column: 4, scope: !150)
!160 = !DILocation(line: 27, column: 2, scope: !76)
!161 = !DILocation(line: 11, column: 27, scope: !68)
!162 = !DILocation(line: 11, column: 2, scope: !68)
!163 = distinct !{!163, !73, !164, !142}
!164 = !DILocation(line: 27, column: 2, scope: !65)
!165 = !DILocation(line: 28, column: 2, scope: !10)
!166 = !DILocation(line: 29, column: 1, scope: !10)
