; ModuleID = 'cjson_minify_v1711.c'
source_filename = "cjson_minify_v1711.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define void @cJSON_Minify(ptr noundef %json) #0 !dbg !15 {
entry:
  %json.addr = alloca ptr, align 8
  %into = alloca ptr, align 8
  store ptr %json, ptr %json.addr, align 8
    #dbg_declare(ptr %json.addr, !19, !DIExpression(), !20)
    #dbg_declare(ptr %into, !21, !DIExpression(), !22)
  %0 = load ptr, ptr %json.addr, align 8, !dbg !23
  store ptr %0, ptr %into, align 8, !dbg !22
  %1 = load ptr, ptr %json.addr, align 8, !dbg !24
  %cmp = icmp eq ptr %1, null, !dbg !26
  br i1 %cmp, label %if.then, label %if.end, !dbg !26

if.then:                                          ; preds = %entry
  br label %return, !dbg !27

if.end:                                           ; preds = %entry
  br label %while.cond, !dbg !29

while.cond:                                       ; preds = %sw.epilog, %if.end
  %2 = load ptr, ptr %json.addr, align 8, !dbg !30
  %arrayidx = getelementptr inbounds i8, ptr %2, i64 0, !dbg !30
  %3 = load i8, ptr %arrayidx, align 1, !dbg !30
  %conv = sext i8 %3 to i32, !dbg !30
  %cmp1 = icmp ne i32 %conv, 0, !dbg !31
  br i1 %cmp1, label %while.body, label %while.end, !dbg !29

while.body:                                       ; preds = %while.cond
  %4 = load ptr, ptr %json.addr, align 8, !dbg !32
  %arrayidx3 = getelementptr inbounds i8, ptr %4, i64 0, !dbg !32
  %5 = load i8, ptr %arrayidx3, align 1, !dbg !32
  %conv4 = sext i8 %5 to i32, !dbg !32
  switch i32 %conv4, label %sw.default [
    i32 32, label %sw.bb
    i32 9, label %sw.bb
    i32 13, label %sw.bb
    i32 10, label %sw.bb
    i32 47, label %sw.bb5
    i32 34, label %sw.bb18
  ], !dbg !34

sw.bb:                                            ; preds = %while.body, %while.body, %while.body, %while.body
  %6 = load ptr, ptr %json.addr, align 8, !dbg !35
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %6, i32 1, !dbg !35
  store ptr %incdec.ptr, ptr %json.addr, align 8, !dbg !35
  br label %sw.epilog, !dbg !37

sw.bb5:                                           ; preds = %while.body
  %7 = load ptr, ptr %json.addr, align 8, !dbg !38
  %arrayidx6 = getelementptr inbounds i8, ptr %7, i64 1, !dbg !38
  %8 = load i8, ptr %arrayidx6, align 1, !dbg !38
  %conv7 = sext i8 %8 to i32, !dbg !38
  %cmp8 = icmp eq i32 %conv7, 47, !dbg !40
  br i1 %cmp8, label %if.then10, label %if.else, !dbg !40

if.then10:                                        ; preds = %sw.bb5
  call void @skip_oneline_comment(ptr noundef %json.addr), !dbg !41
  br label %if.end17, !dbg !43

if.else:                                          ; preds = %sw.bb5
  %9 = load ptr, ptr %json.addr, align 8, !dbg !44
  %arrayidx11 = getelementptr inbounds i8, ptr %9, i64 1, !dbg !44
  %10 = load i8, ptr %arrayidx11, align 1, !dbg !44
  %conv12 = sext i8 %10 to i32, !dbg !44
  %cmp13 = icmp eq i32 %conv12, 42, !dbg !46
  br i1 %cmp13, label %if.then15, label %if.end16, !dbg !46

if.then15:                                        ; preds = %if.else
  call void @skip_multiline_comment(ptr noundef %json.addr), !dbg !47
  br label %if.end16, !dbg !49

if.end16:                                         ; preds = %if.then15, %if.else
  br label %if.end17

if.end17:                                         ; preds = %if.end16, %if.then10
  br label %sw.epilog, !dbg !50

sw.bb18:                                          ; preds = %while.body
  call void @minify_string(ptr noundef %json.addr, ptr noundef %into), !dbg !51
  br label %sw.epilog, !dbg !52

sw.default:                                       ; preds = %while.body
  %11 = load ptr, ptr %json.addr, align 8, !dbg !53
  %arrayidx19 = getelementptr inbounds i8, ptr %11, i64 0, !dbg !53
  %12 = load i8, ptr %arrayidx19, align 1, !dbg !53
  %13 = load ptr, ptr %into, align 8, !dbg !54
  %arrayidx20 = getelementptr inbounds i8, ptr %13, i64 0, !dbg !54
  store i8 %12, ptr %arrayidx20, align 1, !dbg !55
  %14 = load ptr, ptr %json.addr, align 8, !dbg !56
  %incdec.ptr21 = getelementptr inbounds nuw i8, ptr %14, i32 1, !dbg !56
  store ptr %incdec.ptr21, ptr %json.addr, align 8, !dbg !56
  %15 = load ptr, ptr %into, align 8, !dbg !57
  %incdec.ptr22 = getelementptr inbounds nuw i8, ptr %15, i32 1, !dbg !57
  store ptr %incdec.ptr22, ptr %into, align 8, !dbg !57
  br label %sw.epilog, !dbg !58

sw.epilog:                                        ; preds = %sw.default, %sw.bb18, %if.end17, %sw.bb
  br label %while.cond, !dbg !29, !llvm.loop !59

while.end:                                        ; preds = %while.cond
  %16 = load ptr, ptr %into, align 8, !dbg !62
  store i8 0, ptr %16, align 1, !dbg !63
  br label %return, !dbg !64

return:                                           ; preds = %while.end, %if.then
  ret void, !dbg !64
}

; Function Attrs: noinline nounwind ssp uwtable(sync)
define internal void @skip_oneline_comment(ptr noundef %input) #0 !dbg !65 {
entry:
  %input.addr = alloca ptr, align 8
  store ptr %input, ptr %input.addr, align 8
    #dbg_declare(ptr %input.addr, !68, !DIExpression(), !69)
  %0 = load ptr, ptr %input.addr, align 8, !dbg !70
  %1 = load ptr, ptr %0, align 8, !dbg !71
  %add.ptr = getelementptr inbounds nuw i8, ptr %1, i64 2, !dbg !71
  store ptr %add.ptr, ptr %0, align 8, !dbg !71
  br label %for.cond, !dbg !72

for.cond:                                         ; preds = %for.inc, %entry
  %2 = load ptr, ptr %input.addr, align 8, !dbg !73
  %3 = load ptr, ptr %2, align 8, !dbg !76
  %arrayidx = getelementptr inbounds i8, ptr %3, i64 0, !dbg !77
  %4 = load i8, ptr %arrayidx, align 1, !dbg !77
  %conv = sext i8 %4 to i32, !dbg !77
  %cmp = icmp ne i32 %conv, 0, !dbg !78
  br i1 %cmp, label %for.body, label %for.end.loopexit, !dbg !79

for.body:                                         ; preds = %for.cond
  %5 = load ptr, ptr %input.addr, align 8, !dbg !80
  %6 = load ptr, ptr %5, align 8, !dbg !83
  %arrayidx2 = getelementptr inbounds i8, ptr %6, i64 0, !dbg !84
  %7 = load i8, ptr %arrayidx2, align 1, !dbg !84
  %conv3 = sext i8 %7 to i32, !dbg !84
  %cmp4 = icmp eq i32 %conv3, 10, !dbg !85
  br i1 %cmp4, label %if.then, label %if.end, !dbg !85

if.then:                                          ; preds = %for.body
  %8 = load ptr, ptr %input.addr, align 8, !dbg !86
  %9 = load ptr, ptr %8, align 8, !dbg !88
  %add.ptr6 = getelementptr inbounds nuw i8, ptr %9, i64 1, !dbg !88
  store ptr %add.ptr6, ptr %8, align 8, !dbg !88
  br label %for.end, !dbg !89

if.end:                                           ; preds = %for.body
  br label %for.inc, !dbg !90

for.inc:                                          ; preds = %if.end
  %10 = load ptr, ptr %input.addr, align 8, !dbg !91
  %11 = load ptr, ptr %10, align 8, !dbg !92
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %11, i32 1, !dbg !92
  store ptr %incdec.ptr, ptr %10, align 8, !dbg !92
  br label %for.cond, !dbg !93, !llvm.loop !94

for.end.loopexit:                                 ; preds = %for.cond
  br label %for.end, !dbg !96

for.end:                                          ; preds = %for.end.loopexit, %if.then
  ret void, !dbg !96
}

; Function Attrs: noinline nounwind ssp uwtable(sync)
define internal void @skip_multiline_comment(ptr noundef %input) #0 !dbg !97 {
entry:
  %input.addr = alloca ptr, align 8
  store ptr %input, ptr %input.addr, align 8
    #dbg_declare(ptr %input.addr, !98, !DIExpression(), !99)
  %0 = load ptr, ptr %input.addr, align 8, !dbg !100
  %1 = load ptr, ptr %0, align 8, !dbg !101
  %add.ptr = getelementptr inbounds nuw i8, ptr %1, i64 2, !dbg !101
  store ptr %add.ptr, ptr %0, align 8, !dbg !101
  br label %for.cond, !dbg !102

for.cond:                                         ; preds = %for.inc, %entry
  %2 = load ptr, ptr %input.addr, align 8, !dbg !103
  %3 = load ptr, ptr %2, align 8, !dbg !106
  %arrayidx = getelementptr inbounds i8, ptr %3, i64 0, !dbg !107
  %4 = load i8, ptr %arrayidx, align 1, !dbg !107
  %conv = sext i8 %4 to i32, !dbg !107
  %cmp = icmp ne i32 %conv, 0, !dbg !108
  br i1 %cmp, label %for.body, label %for.end.loopexit, !dbg !109

for.body:                                         ; preds = %for.cond
  %5 = load ptr, ptr %input.addr, align 8, !dbg !110
  %6 = load ptr, ptr %5, align 8, !dbg !113
  %arrayidx2 = getelementptr inbounds i8, ptr %6, i64 0, !dbg !114
  %7 = load i8, ptr %arrayidx2, align 1, !dbg !114
  %conv3 = sext i8 %7 to i32, !dbg !114
  %cmp4 = icmp eq i32 %conv3, 42, !dbg !115
  br i1 %cmp4, label %land.lhs.true, label %if.end, !dbg !116

land.lhs.true:                                    ; preds = %for.body
  %8 = load ptr, ptr %input.addr, align 8, !dbg !117
  %9 = load ptr, ptr %8, align 8, !dbg !118
  %arrayidx6 = getelementptr inbounds i8, ptr %9, i64 1, !dbg !119
  %10 = load i8, ptr %arrayidx6, align 1, !dbg !119
  %conv7 = sext i8 %10 to i32, !dbg !119
  %cmp8 = icmp eq i32 %conv7, 47, !dbg !120
  br i1 %cmp8, label %if.then, label %if.end, !dbg !116

if.then:                                          ; preds = %land.lhs.true
  %11 = load ptr, ptr %input.addr, align 8, !dbg !121
  %12 = load ptr, ptr %11, align 8, !dbg !123
  %add.ptr10 = getelementptr inbounds nuw i8, ptr %12, i64 2, !dbg !123
  store ptr %add.ptr10, ptr %11, align 8, !dbg !123
  br label %for.end, !dbg !124

if.end:                                           ; preds = %land.lhs.true, %for.body
  br label %for.inc, !dbg !125

for.inc:                                          ; preds = %if.end
  %13 = load ptr, ptr %input.addr, align 8, !dbg !126
  %14 = load ptr, ptr %13, align 8, !dbg !127
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %14, i32 1, !dbg !127
  store ptr %incdec.ptr, ptr %13, align 8, !dbg !127
  br label %for.cond, !dbg !128, !llvm.loop !129

for.end.loopexit:                                 ; preds = %for.cond
  br label %for.end, !dbg !131

for.end:                                          ; preds = %for.end.loopexit, %if.then
  ret void, !dbg !131
}

; Function Attrs: noinline nounwind ssp uwtable(sync)
define internal void @minify_string(ptr noundef %input, ptr noundef %output) #0 !dbg !132 {
entry:
  %input.addr = alloca ptr, align 8
  %output.addr = alloca ptr, align 8
  store ptr %input, ptr %input.addr, align 8
    #dbg_declare(ptr %input.addr, !135, !DIExpression(), !136)
  store ptr %output, ptr %output.addr, align 8
    #dbg_declare(ptr %output.addr, !137, !DIExpression(), !138)
  %0 = load ptr, ptr %input.addr, align 8, !dbg !139
  %1 = load ptr, ptr %0, align 8, !dbg !140
  %arrayidx = getelementptr inbounds i8, ptr %1, i64 0, !dbg !141
  %2 = load i8, ptr %arrayidx, align 1, !dbg !141
  %3 = load ptr, ptr %output.addr, align 8, !dbg !142
  %4 = load ptr, ptr %3, align 8, !dbg !143
  %arrayidx1 = getelementptr inbounds i8, ptr %4, i64 0, !dbg !144
  store i8 %2, ptr %arrayidx1, align 1, !dbg !145
  %5 = load ptr, ptr %input.addr, align 8, !dbg !146
  %6 = load ptr, ptr %5, align 8, !dbg !147
  %add.ptr = getelementptr inbounds nuw i8, ptr %6, i64 1, !dbg !147
  store ptr %add.ptr, ptr %5, align 8, !dbg !147
  %7 = load ptr, ptr %output.addr, align 8, !dbg !148
  %8 = load ptr, ptr %7, align 8, !dbg !149
  %add.ptr2 = getelementptr inbounds nuw i8, ptr %8, i64 1, !dbg !149
  store ptr %add.ptr2, ptr %7, align 8, !dbg !149
  br label %for.cond, !dbg !150

for.cond:                                         ; preds = %for.inc, %entry
  %9 = load ptr, ptr %input.addr, align 8, !dbg !151
  %10 = load ptr, ptr %9, align 8, !dbg !154
  %arrayidx3 = getelementptr inbounds i8, ptr %10, i64 0, !dbg !155
  %11 = load i8, ptr %arrayidx3, align 1, !dbg !155
  %conv = sext i8 %11 to i32, !dbg !155
  %cmp = icmp ne i32 %conv, 0, !dbg !156
  br i1 %cmp, label %for.body, label %for.end.loopexit, !dbg !157

for.body:                                         ; preds = %for.cond
  %12 = load ptr, ptr %input.addr, align 8, !dbg !158
  %13 = load ptr, ptr %12, align 8, !dbg !160
  %arrayidx5 = getelementptr inbounds i8, ptr %13, i64 0, !dbg !161
  %14 = load i8, ptr %arrayidx5, align 1, !dbg !161
  %15 = load ptr, ptr %output.addr, align 8, !dbg !162
  %16 = load ptr, ptr %15, align 8, !dbg !163
  %arrayidx6 = getelementptr inbounds i8, ptr %16, i64 0, !dbg !164
  store i8 %14, ptr %arrayidx6, align 1, !dbg !165
  %17 = load ptr, ptr %input.addr, align 8, !dbg !166
  %18 = load ptr, ptr %17, align 8, !dbg !168
  %arrayidx7 = getelementptr inbounds i8, ptr %18, i64 0, !dbg !169
  %19 = load i8, ptr %arrayidx7, align 1, !dbg !169
  %conv8 = sext i8 %19 to i32, !dbg !169
  %cmp9 = icmp eq i32 %conv8, 34, !dbg !170
  br i1 %cmp9, label %if.then, label %if.else, !dbg !170

if.then:                                          ; preds = %for.body
  %20 = load ptr, ptr %output.addr, align 8, !dbg !171
  %21 = load ptr, ptr %20, align 8, !dbg !173
  %arrayidx11 = getelementptr inbounds i8, ptr %21, i64 0, !dbg !174
  store i8 34, ptr %arrayidx11, align 1, !dbg !175
  %22 = load ptr, ptr %input.addr, align 8, !dbg !176
  %23 = load ptr, ptr %22, align 8, !dbg !177
  %add.ptr12 = getelementptr inbounds nuw i8, ptr %23, i64 1, !dbg !177
  store ptr %add.ptr12, ptr %22, align 8, !dbg !177
  %24 = load ptr, ptr %output.addr, align 8, !dbg !178
  %25 = load ptr, ptr %24, align 8, !dbg !179
  %add.ptr13 = getelementptr inbounds nuw i8, ptr %25, i64 1, !dbg !179
  store ptr %add.ptr13, ptr %24, align 8, !dbg !179
  br label %for.end, !dbg !180

if.else:                                          ; preds = %for.body
  %26 = load ptr, ptr %input.addr, align 8, !dbg !181
  %27 = load ptr, ptr %26, align 8, !dbg !183
  %arrayidx14 = getelementptr inbounds i8, ptr %27, i64 0, !dbg !184
  %28 = load i8, ptr %arrayidx14, align 1, !dbg !184
  %conv15 = sext i8 %28 to i32, !dbg !184
  %cmp16 = icmp eq i32 %conv15, 92, !dbg !185
  br i1 %cmp16, label %land.lhs.true, label %if.end, !dbg !186

land.lhs.true:                                    ; preds = %if.else
  %29 = load ptr, ptr %input.addr, align 8, !dbg !187
  %30 = load ptr, ptr %29, align 8, !dbg !188
  %arrayidx18 = getelementptr inbounds i8, ptr %30, i64 1, !dbg !189
  %31 = load i8, ptr %arrayidx18, align 1, !dbg !189
  %conv19 = sext i8 %31 to i32, !dbg !189
  %cmp20 = icmp eq i32 %conv19, 34, !dbg !190
  br i1 %cmp20, label %if.then22, label %if.end, !dbg !186

if.then22:                                        ; preds = %land.lhs.true
  %32 = load ptr, ptr %input.addr, align 8, !dbg !191
  %33 = load ptr, ptr %32, align 8, !dbg !193
  %arrayidx23 = getelementptr inbounds i8, ptr %33, i64 1, !dbg !194
  %34 = load i8, ptr %arrayidx23, align 1, !dbg !194
  %35 = load ptr, ptr %output.addr, align 8, !dbg !195
  %36 = load ptr, ptr %35, align 8, !dbg !196
  %arrayidx24 = getelementptr inbounds i8, ptr %36, i64 1, !dbg !197
  store i8 %34, ptr %arrayidx24, align 1, !dbg !198
  %37 = load ptr, ptr %input.addr, align 8, !dbg !199
  %38 = load ptr, ptr %37, align 8, !dbg !200
  %add.ptr25 = getelementptr inbounds nuw i8, ptr %38, i64 1, !dbg !200
  store ptr %add.ptr25, ptr %37, align 8, !dbg !200
  %39 = load ptr, ptr %output.addr, align 8, !dbg !201
  %40 = load ptr, ptr %39, align 8, !dbg !202
  %add.ptr26 = getelementptr inbounds nuw i8, ptr %40, i64 1, !dbg !202
  store ptr %add.ptr26, ptr %39, align 8, !dbg !202
  br label %if.end, !dbg !203

if.end:                                           ; preds = %if.then22, %land.lhs.true, %if.else
  br label %if.end27

if.end27:                                         ; preds = %if.end
  br label %for.inc, !dbg !204

for.inc:                                          ; preds = %if.end27
  %41 = load ptr, ptr %input.addr, align 8, !dbg !205
  %42 = load ptr, ptr %41, align 8, !dbg !206
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %42, i32 1, !dbg !206
  store ptr %incdec.ptr, ptr %41, align 8, !dbg !206
  %43 = load ptr, ptr %output.addr, align 8, !dbg !207
  %44 = load ptr, ptr %43, align 8, !dbg !208
  %incdec.ptr28 = getelementptr inbounds nuw i8, ptr %44, i32 1, !dbg !208
  store ptr %incdec.ptr28, ptr %43, align 8, !dbg !208
  br label %for.cond, !dbg !209, !llvm.loop !210

for.end.loopexit:                                 ; preds = %for.cond
  br label %for.end, !dbg !212

for.end:                                          ; preds = %for.end.loopexit, %if.then
  ret void, !dbg !212
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!14}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "cjson_minify_v1711.c", directory: ".", checksumkind: CSK_MD5, checksum: "0c4ac44182ad8c4015641c0155bc20b5")
!9 = !{!10, !11}
!10 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!11 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !12, size: 64)
!12 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !13, size: 64)
!13 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!14 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!15 = distinct !DISubprogram(name: "cJSON_Minify", scope: !8, file: !8, line: 54, type: !16, scopeLine: 55, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !18)
!16 = !DISubroutineType(types: !17)
!17 = !{null, !12}
!18 = !{}
!19 = !DILocalVariable(name: "json", arg: 1, scope: !15, file: !8, line: 54, type: !12)
!20 = !DILocation(line: 54, column: 25, scope: !15)
!21 = !DILocalVariable(name: "into", scope: !15, file: !8, line: 56, type: !12)
!22 = !DILocation(line: 56, column: 11, scope: !15)
!23 = !DILocation(line: 56, column: 18, scope: !15)
!24 = !DILocation(line: 58, column: 9, scope: !25)
!25 = distinct !DILexicalBlock(scope: !15, file: !8, line: 58, column: 9)
!26 = !DILocation(line: 58, column: 14, scope: !25)
!27 = !DILocation(line: 60, column: 9, scope: !28)
!28 = distinct !DILexicalBlock(scope: !25, file: !8, line: 59, column: 5)
!29 = !DILocation(line: 63, column: 5, scope: !15)
!30 = !DILocation(line: 63, column: 12, scope: !15)
!31 = !DILocation(line: 63, column: 20, scope: !15)
!32 = !DILocation(line: 65, column: 17, scope: !33)
!33 = distinct !DILexicalBlock(scope: !15, file: !8, line: 64, column: 5)
!34 = !DILocation(line: 65, column: 9, scope: !33)
!35 = !DILocation(line: 71, column: 21, scope: !36)
!36 = distinct !DILexicalBlock(scope: !33, file: !8, line: 66, column: 9)
!37 = !DILocation(line: 72, column: 17, scope: !36)
!38 = !DILocation(line: 75, column: 21, scope: !39)
!39 = distinct !DILexicalBlock(scope: !36, file: !8, line: 75, column: 21)
!40 = !DILocation(line: 75, column: 29, scope: !39)
!41 = !DILocation(line: 77, column: 21, scope: !42)
!42 = distinct !DILexicalBlock(scope: !39, file: !8, line: 76, column: 17)
!43 = !DILocation(line: 78, column: 17, scope: !42)
!44 = !DILocation(line: 79, column: 26, scope: !45)
!45 = distinct !DILexicalBlock(scope: !39, file: !8, line: 79, column: 26)
!46 = !DILocation(line: 79, column: 34, scope: !45)
!47 = !DILocation(line: 81, column: 21, scope: !48)
!48 = distinct !DILexicalBlock(scope: !45, file: !8, line: 80, column: 17)
!49 = !DILocation(line: 82, column: 17, scope: !48)
!50 = !DILocation(line: 83, column: 17, scope: !36)
!51 = !DILocation(line: 86, column: 17, scope: !36)
!52 = !DILocation(line: 87, column: 17, scope: !36)
!53 = !DILocation(line: 90, column: 27, scope: !36)
!54 = !DILocation(line: 90, column: 17, scope: !36)
!55 = !DILocation(line: 90, column: 25, scope: !36)
!56 = !DILocation(line: 91, column: 21, scope: !36)
!57 = !DILocation(line: 92, column: 21, scope: !36)
!58 = !DILocation(line: 93, column: 9, scope: !36)
!59 = distinct !{!59, !29, !60, !61}
!60 = !DILocation(line: 94, column: 5, scope: !15)
!61 = !{!"llvm.loop.mustprogress"}
!62 = !DILocation(line: 97, column: 6, scope: !15)
!63 = !DILocation(line: 97, column: 11, scope: !15)
!64 = !DILocation(line: 98, column: 1, scope: !15)
!65 = distinct !DISubprogram(name: "skip_oneline_comment", scope: !8, file: !8, line: 5, type: !66, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !7, retainedNodes: !18)
!66 = !DISubroutineType(types: !67)
!67 = !{null, !11}
!68 = !DILocalVariable(name: "input", arg: 1, scope: !65, file: !8, line: 5, type: !11)
!69 = !DILocation(line: 5, column: 41, scope: !65)
!70 = !DILocation(line: 7, column: 6, scope: !65)
!71 = !DILocation(line: 7, column: 12, scope: !65)
!72 = !DILocation(line: 9, column: 5, scope: !65)
!73 = !DILocation(line: 9, column: 14, scope: !74)
!74 = distinct !DILexicalBlock(scope: !75, file: !8, line: 9, column: 5)
!75 = distinct !DILexicalBlock(scope: !65, file: !8, line: 9, column: 5)
!76 = !DILocation(line: 9, column: 13, scope: !74)
!77 = !DILocation(line: 9, column: 12, scope: !74)
!78 = !DILocation(line: 9, column: 24, scope: !74)
!79 = !DILocation(line: 9, column: 5, scope: !75)
!80 = !DILocation(line: 11, column: 15, scope: !81)
!81 = distinct !DILexicalBlock(scope: !82, file: !8, line: 11, column: 13)
!82 = distinct !DILexicalBlock(scope: !74, file: !8, line: 10, column: 5)
!83 = !DILocation(line: 11, column: 14, scope: !81)
!84 = !DILocation(line: 11, column: 13, scope: !81)
!85 = !DILocation(line: 11, column: 25, scope: !81)
!86 = !DILocation(line: 12, column: 14, scope: !87)
!87 = distinct !DILexicalBlock(scope: !81, file: !8, line: 11, column: 34)
!88 = !DILocation(line: 12, column: 20, scope: !87)
!89 = !DILocation(line: 13, column: 13, scope: !87)
!90 = !DILocation(line: 15, column: 5, scope: !82)
!91 = !DILocation(line: 9, column: 37, scope: !74)
!92 = !DILocation(line: 9, column: 33, scope: !74)
!93 = !DILocation(line: 9, column: 5, scope: !74)
!94 = distinct !{!94, !79, !95, !61}
!95 = !DILocation(line: 15, column: 5, scope: !75)
!96 = !DILocation(line: 16, column: 1, scope: !65)
!97 = distinct !DISubprogram(name: "skip_multiline_comment", scope: !8, file: !8, line: 18, type: !66, scopeLine: 19, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !7, retainedNodes: !18)
!98 = !DILocalVariable(name: "input", arg: 1, scope: !97, file: !8, line: 18, type: !11)
!99 = !DILocation(line: 18, column: 43, scope: !97)
!100 = !DILocation(line: 20, column: 6, scope: !97)
!101 = !DILocation(line: 20, column: 12, scope: !97)
!102 = !DILocation(line: 22, column: 5, scope: !97)
!103 = !DILocation(line: 22, column: 14, scope: !104)
!104 = distinct !DILexicalBlock(scope: !105, file: !8, line: 22, column: 5)
!105 = distinct !DILexicalBlock(scope: !97, file: !8, line: 22, column: 5)
!106 = !DILocation(line: 22, column: 13, scope: !104)
!107 = !DILocation(line: 22, column: 12, scope: !104)
!108 = !DILocation(line: 22, column: 24, scope: !104)
!109 = !DILocation(line: 22, column: 5, scope: !105)
!110 = !DILocation(line: 24, column: 16, scope: !111)
!111 = distinct !DILexicalBlock(scope: !112, file: !8, line: 24, column: 13)
!112 = distinct !DILexicalBlock(scope: !104, file: !8, line: 23, column: 5)
!113 = !DILocation(line: 24, column: 15, scope: !111)
!114 = !DILocation(line: 24, column: 14, scope: !111)
!115 = !DILocation(line: 24, column: 26, scope: !111)
!116 = !DILocation(line: 24, column: 34, scope: !111)
!117 = !DILocation(line: 24, column: 40, scope: !111)
!118 = !DILocation(line: 24, column: 39, scope: !111)
!119 = !DILocation(line: 24, column: 38, scope: !111)
!120 = !DILocation(line: 24, column: 50, scope: !111)
!121 = !DILocation(line: 26, column: 14, scope: !122)
!122 = distinct !DILexicalBlock(scope: !111, file: !8, line: 25, column: 9)
!123 = !DILocation(line: 26, column: 20, scope: !122)
!124 = !DILocation(line: 27, column: 13, scope: !122)
!125 = !DILocation(line: 29, column: 5, scope: !112)
!126 = !DILocation(line: 22, column: 37, scope: !104)
!127 = !DILocation(line: 22, column: 33, scope: !104)
!128 = !DILocation(line: 22, column: 5, scope: !104)
!129 = distinct !{!129, !109, !130, !61}
!130 = !DILocation(line: 29, column: 5, scope: !105)
!131 = !DILocation(line: 30, column: 1, scope: !97)
!132 = distinct !DISubprogram(name: "minify_string", scope: !8, file: !8, line: 32, type: !133, scopeLine: 32, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !7, retainedNodes: !18)
!133 = !DISubroutineType(types: !134)
!134 = !{null, !11, !11}
!135 = !DILocalVariable(name: "input", arg: 1, scope: !132, file: !8, line: 32, type: !11)
!136 = !DILocation(line: 32, column: 34, scope: !132)
!137 = !DILocalVariable(name: "output", arg: 2, scope: !132, file: !8, line: 32, type: !11)
!138 = !DILocation(line: 32, column: 48, scope: !132)
!139 = !DILocation(line: 33, column: 22, scope: !132)
!140 = !DILocation(line: 33, column: 21, scope: !132)
!141 = !DILocation(line: 33, column: 20, scope: !132)
!142 = !DILocation(line: 33, column: 7, scope: !132)
!143 = !DILocation(line: 33, column: 6, scope: !132)
!144 = !DILocation(line: 33, column: 5, scope: !132)
!145 = !DILocation(line: 33, column: 18, scope: !132)
!146 = !DILocation(line: 34, column: 6, scope: !132)
!147 = !DILocation(line: 34, column: 12, scope: !132)
!148 = !DILocation(line: 35, column: 6, scope: !132)
!149 = !DILocation(line: 35, column: 13, scope: !132)
!150 = !DILocation(line: 38, column: 5, scope: !132)
!151 = !DILocation(line: 38, column: 14, scope: !152)
!152 = distinct !DILexicalBlock(scope: !153, file: !8, line: 38, column: 5)
!153 = distinct !DILexicalBlock(scope: !132, file: !8, line: 38, column: 5)
!154 = !DILocation(line: 38, column: 13, scope: !152)
!155 = !DILocation(line: 38, column: 12, scope: !152)
!156 = !DILocation(line: 38, column: 24, scope: !152)
!157 = !DILocation(line: 38, column: 5, scope: !153)
!158 = !DILocation(line: 39, column: 26, scope: !159)
!159 = distinct !DILexicalBlock(scope: !152, file: !8, line: 38, column: 64)
!160 = !DILocation(line: 39, column: 25, scope: !159)
!161 = !DILocation(line: 39, column: 24, scope: !159)
!162 = !DILocation(line: 39, column: 11, scope: !159)
!163 = !DILocation(line: 39, column: 10, scope: !159)
!164 = !DILocation(line: 39, column: 9, scope: !159)
!165 = !DILocation(line: 39, column: 22, scope: !159)
!166 = !DILocation(line: 41, column: 15, scope: !167)
!167 = distinct !DILexicalBlock(scope: !159, file: !8, line: 41, column: 13)
!168 = !DILocation(line: 41, column: 14, scope: !167)
!169 = !DILocation(line: 41, column: 13, scope: !167)
!170 = !DILocation(line: 41, column: 25, scope: !167)
!171 = !DILocation(line: 42, column: 15, scope: !172)
!172 = distinct !DILexicalBlock(scope: !167, file: !8, line: 41, column: 34)
!173 = !DILocation(line: 42, column: 14, scope: !172)
!174 = !DILocation(line: 42, column: 13, scope: !172)
!175 = !DILocation(line: 42, column: 26, scope: !172)
!176 = !DILocation(line: 43, column: 14, scope: !172)
!177 = !DILocation(line: 43, column: 20, scope: !172)
!178 = !DILocation(line: 44, column: 14, scope: !172)
!179 = !DILocation(line: 44, column: 21, scope: !172)
!180 = !DILocation(line: 45, column: 13, scope: !172)
!181 = !DILocation(line: 46, column: 23, scope: !182)
!182 = distinct !DILexicalBlock(scope: !167, file: !8, line: 46, column: 20)
!183 = !DILocation(line: 46, column: 22, scope: !182)
!184 = !DILocation(line: 46, column: 21, scope: !182)
!185 = !DILocation(line: 46, column: 33, scope: !182)
!186 = !DILocation(line: 46, column: 42, scope: !182)
!187 = !DILocation(line: 46, column: 48, scope: !182)
!188 = !DILocation(line: 46, column: 47, scope: !182)
!189 = !DILocation(line: 46, column: 46, scope: !182)
!190 = !DILocation(line: 46, column: 58, scope: !182)
!191 = !DILocation(line: 47, column: 30, scope: !192)
!192 = distinct !DILexicalBlock(scope: !182, file: !8, line: 46, column: 68)
!193 = !DILocation(line: 47, column: 29, scope: !192)
!194 = !DILocation(line: 47, column: 28, scope: !192)
!195 = !DILocation(line: 47, column: 15, scope: !192)
!196 = !DILocation(line: 47, column: 14, scope: !192)
!197 = !DILocation(line: 47, column: 13, scope: !192)
!198 = !DILocation(line: 47, column: 26, scope: !192)
!199 = !DILocation(line: 48, column: 14, scope: !192)
!200 = !DILocation(line: 48, column: 20, scope: !192)
!201 = !DILocation(line: 49, column: 14, scope: !192)
!202 = !DILocation(line: 49, column: 21, scope: !192)
!203 = !DILocation(line: 50, column: 9, scope: !192)
!204 = !DILocation(line: 51, column: 5, scope: !159)
!205 = !DILocation(line: 38, column: 43, scope: !152)
!206 = !DILocation(line: 38, column: 39, scope: !152)
!207 = !DILocation(line: 38, column: 55, scope: !152)
!208 = !DILocation(line: 38, column: 51, scope: !152)
!209 = !DILocation(line: 38, column: 5, scope: !152)
!210 = distinct !{!210, !157, !211, !61}
!211 = !DILocation(line: 51, column: 5, scope: !153)
!212 = !DILocation(line: 52, column: 1, scope: !132)
