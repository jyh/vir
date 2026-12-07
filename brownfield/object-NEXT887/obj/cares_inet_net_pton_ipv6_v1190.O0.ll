; ModuleID = 'cares_inet_net_pton_ipv6_v1190.c'
source_filename = "cares_inet_net_pton_ipv6_v1190.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

@inet_net_pton_ipv6.xdigits_l = internal constant [17 x i8] c"0123456789abcdef\00", align 1, !dbg !0
@inet_net_pton_ipv6.xdigits_u = internal constant [17 x i8] c"0123456789ABCDEF\00", align 1, !dbg !21

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @inet_net_pton_ipv6(ptr noundef %src, ptr noundef %dst, i64 noundef %size) #0 !dbg !2 {
entry:
  %retval = alloca i32, align 4
  %src.addr = alloca ptr, align 8
  %dst.addr = alloca ptr, align 8
  %size.addr = alloca i64, align 8
  %tmp = alloca [16 x i8], align 1
  %tp = alloca ptr, align 8
  %endp = alloca ptr, align 8
  %colonp = alloca ptr, align 8
  %xdigits = alloca ptr, align 8
  %curtok = alloca ptr, align 8
  %ch = alloca i32, align 4
  %saw_xdigit = alloca i32, align 4
  %val = alloca i32, align 4
  %digits = alloca i32, align 4
  %bits = alloca i32, align 4
  %bytes = alloca i64, align 8
  %words = alloca i32, align 4
  %ipv4 = alloca i32, align 4
  %pch = alloca ptr, align 8
  %n = alloca i64, align 8
  %i = alloca i64, align 8
  store ptr %src, ptr %src.addr, align 8
    #dbg_declare(ptr %src.addr, !35, !DIExpression(), !36)
  store ptr %dst, ptr %dst.addr, align 8
    #dbg_declare(ptr %dst.addr, !37, !DIExpression(), !38)
  store i64 %size, ptr %size.addr, align 8
    #dbg_declare(ptr %size.addr, !39, !DIExpression(), !40)
    #dbg_declare(ptr %tmp, !41, !DIExpression(), !45)
    #dbg_declare(ptr %tp, !46, !DIExpression(), !47)
    #dbg_declare(ptr %endp, !48, !DIExpression(), !49)
    #dbg_declare(ptr %colonp, !50, !DIExpression(), !51)
    #dbg_declare(ptr %xdigits, !52, !DIExpression(), !53)
    #dbg_declare(ptr %curtok, !54, !DIExpression(), !55)
    #dbg_declare(ptr %ch, !56, !DIExpression(), !57)
    #dbg_declare(ptr %saw_xdigit, !58, !DIExpression(), !59)
    #dbg_declare(ptr %val, !60, !DIExpression(), !62)
    #dbg_declare(ptr %digits, !63, !DIExpression(), !64)
    #dbg_declare(ptr %bits, !65, !DIExpression(), !66)
    #dbg_declare(ptr %bytes, !67, !DIExpression(), !68)
    #dbg_declare(ptr %words, !69, !DIExpression(), !70)
    #dbg_declare(ptr %ipv4, !71, !DIExpression(), !72)
  %arraydecay = getelementptr inbounds [16 x i8], ptr %tmp, i64 0, i64 0, !dbg !73
  store ptr %arraydecay, ptr %tp, align 8, !dbg !73
  call void @llvm.memset.p0.i64(ptr align 1 %arraydecay, i8 0, i64 16, i1 false), !dbg !73
  %0 = load ptr, ptr %tp, align 8, !dbg !74
  %add.ptr = getelementptr inbounds i8, ptr %0, i64 16, !dbg !75
  store ptr %add.ptr, ptr %endp, align 8, !dbg !76
  store ptr null, ptr %colonp, align 8, !dbg !77
  %1 = load ptr, ptr %src.addr, align 8, !dbg !78
  %2 = load i8, ptr %1, align 1, !dbg !80
  %conv = sext i8 %2 to i32, !dbg !80
  %cmp = icmp eq i32 %conv, 58, !dbg !81
  br i1 %cmp, label %if.then, label %if.end6, !dbg !81

if.then:                                          ; preds = %entry
  %3 = load ptr, ptr %src.addr, align 8, !dbg !82
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %3, i32 1, !dbg !82
  store ptr %incdec.ptr, ptr %src.addr, align 8, !dbg !82
  %4 = load i8, ptr %incdec.ptr, align 1, !dbg !84
  %conv2 = sext i8 %4 to i32, !dbg !84
  %cmp3 = icmp ne i32 %conv2, 58, !dbg !85
  br i1 %cmp3, label %if.then5, label %if.end, !dbg !85

if.then5:                                         ; preds = %if.then
  br label %enoent, !dbg !86

if.end:                                           ; preds = %if.then
  br label %if.end6, !dbg !87

if.end6:                                          ; preds = %if.end, %entry
  %5 = load ptr, ptr %src.addr, align 8, !dbg !88
  store ptr %5, ptr %curtok, align 8, !dbg !89
  store i32 0, ptr %saw_xdigit, align 4, !dbg !90
  store i32 0, ptr %val, align 4, !dbg !91
  store i32 0, ptr %digits, align 4, !dbg !92
  store i32 -1, ptr %bits, align 4, !dbg !93
  store i32 0, ptr %ipv4, align 4, !dbg !94
  br label %while.cond, !dbg !95

while.cond:                                       ; preds = %while.cond.backedge, %if.end6
  %6 = load ptr, ptr %src.addr, align 8, !dbg !96
  %incdec.ptr7 = getelementptr inbounds nuw i8, ptr %6, i32 1, !dbg !96
  store ptr %incdec.ptr7, ptr %src.addr, align 8, !dbg !96
  %7 = load i8, ptr %6, align 1, !dbg !97
  %conv8 = sext i8 %7 to i32, !dbg !97
  store i32 %conv8, ptr %ch, align 4, !dbg !98
  %cmp9 = icmp ne i32 %conv8, 0, !dbg !99
  br i1 %cmp9, label %while.body, label %while.end.loopexit, !dbg !95

while.body:                                       ; preds = %while.cond
    #dbg_declare(ptr %pch, !100, !DIExpression(), !102)
  store ptr @inet_net_pton_ipv6.xdigits_l, ptr %xdigits, align 8, !dbg !103
  %8 = load i32, ptr %ch, align 4, !dbg !105
  %call = call ptr @strchr(ptr noundef @inet_net_pton_ipv6.xdigits_l, i32 noundef %8) #5, !dbg !106
  store ptr %call, ptr %pch, align 8, !dbg !107
  %cmp11 = icmp eq ptr %call, null, !dbg !108
  br i1 %cmp11, label %if.then13, label %if.end15, !dbg !108

if.then13:                                        ; preds = %while.body
  store ptr @inet_net_pton_ipv6.xdigits_u, ptr %xdigits, align 8, !dbg !109
  %9 = load i32, ptr %ch, align 4, !dbg !110
  %call14 = call ptr @strchr(ptr noundef @inet_net_pton_ipv6.xdigits_u, i32 noundef %9) #5, !dbg !111
  store ptr %call14, ptr %pch, align 8, !dbg !112
  br label %if.end15, !dbg !113

if.end15:                                         ; preds = %if.then13, %while.body
  %10 = load ptr, ptr %pch, align 8, !dbg !114
  %cmp16 = icmp ne ptr %10, null, !dbg !116
  br i1 %cmp16, label %if.then18, label %if.end24, !dbg !116

if.then18:                                        ; preds = %if.end15
  %11 = load i32, ptr %val, align 4, !dbg !117
  %shl = shl i32 %11, 4, !dbg !117
  store i32 %shl, ptr %val, align 4, !dbg !117
  %12 = load ptr, ptr %pch, align 8, !dbg !119
  %13 = load ptr, ptr %xdigits, align 8, !dbg !120
  %sub.ptr.lhs.cast = ptrtoint ptr %12 to i64, !dbg !121
  %sub.ptr.rhs.cast = ptrtoint ptr %13 to i64, !dbg !121
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !121
  %call19 = call i32 @aresx_sztoui(i64 noundef %sub.ptr.sub), !dbg !122
  %14 = load i32, ptr %val, align 4, !dbg !123
  %or = or i32 %14, %call19, !dbg !123
  store i32 %or, ptr %val, align 4, !dbg !123
  %15 = load i32, ptr %digits, align 4, !dbg !124
  %inc = add nsw i32 %15, 1, !dbg !124
  store i32 %inc, ptr %digits, align 4, !dbg !124
  %cmp20 = icmp sgt i32 %inc, 4, !dbg !126
  br i1 %cmp20, label %if.then22, label %if.end23, !dbg !126

if.then22:                                        ; preds = %if.then18
  br label %enoent, !dbg !127

if.end23:                                         ; preds = %if.then18
  store i32 1, ptr %saw_xdigit, align 4, !dbg !128
  br label %while.cond.backedge, !dbg !129

while.cond.backedge:                              ; preds = %if.end23, %if.end31, %if.end42
  br label %while.cond, !dbg !96, !llvm.loop !130

if.end24:                                         ; preds = %if.end15
  %16 = load i32, ptr %ch, align 4, !dbg !133
  %cmp25 = icmp eq i32 %16, 58, !dbg !135
  br i1 %cmp25, label %if.then27, label %if.end48, !dbg !135

if.then27:                                        ; preds = %if.end24
  %17 = load ptr, ptr %src.addr, align 8, !dbg !136
  store ptr %17, ptr %curtok, align 8, !dbg !138
  %18 = load i32, ptr %saw_xdigit, align 4, !dbg !139
  %tobool = icmp ne i32 %18, 0, !dbg !139
  br i1 %tobool, label %if.else, label %if.then28, !dbg !141

if.then28:                                        ; preds = %if.then27
  %19 = load ptr, ptr %colonp, align 8, !dbg !142
  %tobool29 = icmp ne ptr %19, null, !dbg !142
  br i1 %tobool29, label %if.then30, label %if.end31, !dbg !142

if.then30:                                        ; preds = %if.then28
  br label %enoent, !dbg !145

if.end31:                                         ; preds = %if.then28
  %20 = load ptr, ptr %tp, align 8, !dbg !146
  store ptr %20, ptr %colonp, align 8, !dbg !147
  br label %while.cond.backedge, !dbg !148

if.else:                                          ; preds = %if.then27
  %21 = load ptr, ptr %src.addr, align 8, !dbg !149
  %22 = load i8, ptr %21, align 1, !dbg !151
  %conv32 = sext i8 %22 to i32, !dbg !151
  %cmp33 = icmp eq i32 %conv32, 0, !dbg !152
  br i1 %cmp33, label %if.then35, label %if.end36, !dbg !152

if.then35:                                        ; preds = %if.else
  br label %enoent, !dbg !153

if.end36:                                         ; preds = %if.else
  br label %if.end37

if.end37:                                         ; preds = %if.end36
  %23 = load ptr, ptr %tp, align 8, !dbg !154
  %add.ptr38 = getelementptr inbounds i8, ptr %23, i64 2, !dbg !156
  %24 = load ptr, ptr %endp, align 8, !dbg !157
  %cmp39 = icmp ugt ptr %add.ptr38, %24, !dbg !158
  br i1 %cmp39, label %if.then41, label %if.end42, !dbg !158

if.then41:                                        ; preds = %if.end37
  store i32 0, ptr %retval, align 4, !dbg !159
  br label %return, !dbg !159

if.end42:                                         ; preds = %if.end37
  %25 = load i32, ptr %val, align 4, !dbg !160
  %shr = lshr i32 %25, 8, !dbg !161
  %and = and i32 %shr, 255, !dbg !162
  %conv43 = trunc i32 %and to i8, !dbg !163
  %26 = load ptr, ptr %tp, align 8, !dbg !164
  %incdec.ptr44 = getelementptr inbounds nuw i8, ptr %26, i32 1, !dbg !164
  store ptr %incdec.ptr44, ptr %tp, align 8, !dbg !164
  store i8 %conv43, ptr %26, align 1, !dbg !165
  %27 = load i32, ptr %val, align 4, !dbg !166
  %and45 = and i32 %27, 255, !dbg !167
  %conv46 = trunc i32 %and45 to i8, !dbg !168
  %28 = load ptr, ptr %tp, align 8, !dbg !169
  %incdec.ptr47 = getelementptr inbounds nuw i8, ptr %28, i32 1, !dbg !169
  store ptr %incdec.ptr47, ptr %tp, align 8, !dbg !169
  store i8 %conv46, ptr %28, align 1, !dbg !170
  store i32 0, ptr %saw_xdigit, align 4, !dbg !171
  store i32 0, ptr %digits, align 4, !dbg !172
  store i32 0, ptr %val, align 4, !dbg !173
  br label %while.cond.backedge, !dbg !174

if.end48:                                         ; preds = %if.end24
  %29 = load i32, ptr %ch, align 4, !dbg !175
  %cmp49 = icmp eq i32 %29, 46, !dbg !177
  br i1 %cmp49, label %land.lhs.true, label %if.end60, !dbg !178

land.lhs.true:                                    ; preds = %if.end48
  %30 = load ptr, ptr %tp, align 8, !dbg !179
  %add.ptr51 = getelementptr inbounds i8, ptr %30, i64 4, !dbg !180
  %31 = load ptr, ptr %endp, align 8, !dbg !181
  %cmp52 = icmp ule ptr %add.ptr51, %31, !dbg !182
  br i1 %cmp52, label %land.lhs.true54, label %if.end60, !dbg !183

land.lhs.true54:                                  ; preds = %land.lhs.true
  %32 = load ptr, ptr %curtok, align 8, !dbg !184
  %33 = load ptr, ptr %tp, align 8, !dbg !185
  %call55 = call i32 @getv4(ptr noundef %32, ptr noundef %33, ptr noundef %bits), !dbg !186
  %cmp56 = icmp sgt i32 %call55, 0, !dbg !187
  br i1 %cmp56, label %if.then58, label %if.end60, !dbg !183

if.then58:                                        ; preds = %land.lhs.true54
  %34 = load ptr, ptr %tp, align 8, !dbg !188
  %add.ptr59 = getelementptr inbounds i8, ptr %34, i64 4, !dbg !188
  store ptr %add.ptr59, ptr %tp, align 8, !dbg !188
  store i32 0, ptr %saw_xdigit, align 4, !dbg !190
  store i32 1, ptr %ipv4, align 4, !dbg !191
  br label %while.end, !dbg !192

if.end60:                                         ; preds = %land.lhs.true54, %land.lhs.true, %if.end48
  %35 = load i32, ptr %ch, align 4, !dbg !193
  %cmp61 = icmp eq i32 %35, 47, !dbg !195
  br i1 %cmp61, label %land.lhs.true63, label %if.end68, !dbg !196

land.lhs.true63:                                  ; preds = %if.end60
  %36 = load ptr, ptr %src.addr, align 8, !dbg !197
  %call64 = call i32 @getbits(ptr noundef %36, ptr noundef %bits), !dbg !198
  %cmp65 = icmp sgt i32 %call64, 0, !dbg !199
  br i1 %cmp65, label %if.then67, label %if.end68, !dbg !196

if.then67:                                        ; preds = %land.lhs.true63
  br label %while.end, !dbg !200

if.end68:                                         ; preds = %land.lhs.true63, %if.end60
  br label %enoent, !dbg !201

while.end.loopexit:                               ; preds = %while.cond
  br label %while.end, !dbg !202

while.end:                                        ; preds = %while.end.loopexit, %if.then67, %if.then58
  %37 = load i32, ptr %saw_xdigit, align 4, !dbg !202
  %tobool69 = icmp ne i32 %37, 0, !dbg !202
  br i1 %tobool69, label %if.then70, label %if.end83, !dbg !202

if.then70:                                        ; preds = %while.end
  %38 = load ptr, ptr %tp, align 8, !dbg !204
  %add.ptr71 = getelementptr inbounds i8, ptr %38, i64 2, !dbg !207
  %39 = load ptr, ptr %endp, align 8, !dbg !208
  %cmp72 = icmp ugt ptr %add.ptr71, %39, !dbg !209
  br i1 %cmp72, label %if.then74, label %if.end75, !dbg !209

if.then74:                                        ; preds = %if.then70
  br label %enoent, !dbg !210

if.end75:                                         ; preds = %if.then70
  %40 = load i32, ptr %val, align 4, !dbg !211
  %shr76 = lshr i32 %40, 8, !dbg !212
  %and77 = and i32 %shr76, 255, !dbg !213
  %conv78 = trunc i32 %and77 to i8, !dbg !214
  %41 = load ptr, ptr %tp, align 8, !dbg !215
  %incdec.ptr79 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !215
  store ptr %incdec.ptr79, ptr %tp, align 8, !dbg !215
  store i8 %conv78, ptr %41, align 1, !dbg !216
  %42 = load i32, ptr %val, align 4, !dbg !217
  %and80 = and i32 %42, 255, !dbg !218
  %conv81 = trunc i32 %and80 to i8, !dbg !219
  %43 = load ptr, ptr %tp, align 8, !dbg !220
  %incdec.ptr82 = getelementptr inbounds nuw i8, ptr %43, i32 1, !dbg !220
  store ptr %incdec.ptr82, ptr %tp, align 8, !dbg !220
  store i8 %conv81, ptr %43, align 1, !dbg !221
  br label %if.end83, !dbg !222

if.end83:                                         ; preds = %if.end75, %while.end
  %44 = load i32, ptr %bits, align 4, !dbg !223
  %cmp84 = icmp eq i32 %44, -1, !dbg !225
  br i1 %cmp84, label %if.then86, label %if.end87, !dbg !225

if.then86:                                        ; preds = %if.end83
  store i32 128, ptr %bits, align 4, !dbg !226
  br label %if.end87, !dbg !227

if.end87:                                         ; preds = %if.then86, %if.end83
  %45 = load i32, ptr %bits, align 4, !dbg !228
  %add = add nsw i32 %45, 15, !dbg !229
  %div = sdiv i32 %add, 16, !dbg !230
  store i32 %div, ptr %words, align 4, !dbg !231
  %46 = load i32, ptr %words, align 4, !dbg !232
  %cmp88 = icmp slt i32 %46, 2, !dbg !234
  br i1 %cmp88, label %if.then90, label %if.end91, !dbg !234

if.then90:                                        ; preds = %if.end87
  store i32 2, ptr %words, align 4, !dbg !235
  br label %if.end91, !dbg !236

if.end91:                                         ; preds = %if.then90, %if.end87
  %47 = load i32, ptr %ipv4, align 4, !dbg !237
  %tobool92 = icmp ne i32 %47, 0, !dbg !237
  br i1 %tobool92, label %if.then93, label %if.end94, !dbg !237

if.then93:                                        ; preds = %if.end91
  store i32 8, ptr %words, align 4, !dbg !239
  br label %if.end94, !dbg !240

if.end94:                                         ; preds = %if.then93, %if.end91
  %arraydecay95 = getelementptr inbounds [16 x i8], ptr %tmp, i64 0, i64 0, !dbg !241
  %48 = load i32, ptr %words, align 4, !dbg !242
  %mul = mul nsw i32 2, %48, !dbg !243
  %idx.ext = sext i32 %mul to i64, !dbg !244
  %add.ptr96 = getelementptr inbounds i8, ptr %arraydecay95, i64 %idx.ext, !dbg !244
  store ptr %add.ptr96, ptr %endp, align 8, !dbg !245
  %49 = load ptr, ptr %colonp, align 8, !dbg !246
  %cmp97 = icmp ne ptr %49, null, !dbg !248
  br i1 %cmp97, label %if.then99, label %if.end117, !dbg !248

if.then99:                                        ; preds = %if.end94
    #dbg_declare(ptr %n, !249, !DIExpression(), !257)
  %50 = load ptr, ptr %tp, align 8, !dbg !258
  %51 = load ptr, ptr %colonp, align 8, !dbg !259
  %sub.ptr.lhs.cast100 = ptrtoint ptr %50 to i64, !dbg !260
  %sub.ptr.rhs.cast101 = ptrtoint ptr %51 to i64, !dbg !260
  %sub.ptr.sub102 = sub i64 %sub.ptr.lhs.cast100, %sub.ptr.rhs.cast101, !dbg !260
  store i64 %sub.ptr.sub102, ptr %n, align 8, !dbg !257
    #dbg_declare(ptr %i, !261, !DIExpression(), !262)
  %52 = load ptr, ptr %tp, align 8, !dbg !263
  %53 = load ptr, ptr %endp, align 8, !dbg !265
  %cmp103 = icmp eq ptr %52, %53, !dbg !266
  br i1 %cmp103, label %if.then105, label %if.end106, !dbg !266

if.then105:                                       ; preds = %if.then99
  br label %enoent, !dbg !267

if.end106:                                        ; preds = %if.then99
  store i64 1, ptr %i, align 8, !dbg !268
  br label %for.cond, !dbg !270

for.cond:                                         ; preds = %for.inc, %if.end106
  %54 = load i64, ptr %i, align 8, !dbg !271
  %55 = load i64, ptr %n, align 8, !dbg !273
  %cmp107 = icmp sle i64 %54, %55, !dbg !274
  br i1 %cmp107, label %for.body, label %for.end, !dbg !275

for.body:                                         ; preds = %for.cond
  %56 = load ptr, ptr %colonp, align 8, !dbg !276
  %57 = load i64, ptr %n, align 8, !dbg !278
  %add.ptr109 = getelementptr inbounds i8, ptr %56, i64 %57, !dbg !279
  %58 = load i64, ptr %i, align 8, !dbg !280
  %idx.neg = sub i64 0, %58, !dbg !281
  %add.ptr110 = getelementptr inbounds i8, ptr %add.ptr109, i64 %idx.neg, !dbg !281
  %59 = load i8, ptr %add.ptr110, align 1, !dbg !282
  %60 = load ptr, ptr %endp, align 8, !dbg !283
  %61 = load i64, ptr %i, align 8, !dbg !284
  %idx.neg111 = sub i64 0, %61, !dbg !285
  %add.ptr112 = getelementptr inbounds i8, ptr %60, i64 %idx.neg111, !dbg !285
  store i8 %59, ptr %add.ptr112, align 1, !dbg !286
  %62 = load ptr, ptr %colonp, align 8, !dbg !287
  %63 = load i64, ptr %n, align 8, !dbg !288
  %add.ptr113 = getelementptr inbounds i8, ptr %62, i64 %63, !dbg !289
  %64 = load i64, ptr %i, align 8, !dbg !290
  %idx.neg114 = sub i64 0, %64, !dbg !291
  %add.ptr115 = getelementptr inbounds i8, ptr %add.ptr113, i64 %idx.neg114, !dbg !291
  store i8 0, ptr %add.ptr115, align 1, !dbg !292
  br label %for.inc, !dbg !293

for.inc:                                          ; preds = %for.body
  %65 = load i64, ptr %i, align 8, !dbg !294
  %inc116 = add nsw i64 %65, 1, !dbg !294
  store i64 %inc116, ptr %i, align 8, !dbg !294
  br label %for.cond, !dbg !295, !llvm.loop !296

for.end:                                          ; preds = %for.cond
  %66 = load ptr, ptr %endp, align 8, !dbg !298
  store ptr %66, ptr %tp, align 8, !dbg !299
  br label %if.end117, !dbg !300

if.end117:                                        ; preds = %for.end, %if.end94
  %67 = load ptr, ptr %tp, align 8, !dbg !301
  %68 = load ptr, ptr %endp, align 8, !dbg !303
  %cmp118 = icmp ne ptr %67, %68, !dbg !304
  br i1 %cmp118, label %if.then120, label %if.end121, !dbg !304

if.then120:                                       ; preds = %if.end117
  br label %enoent, !dbg !305

if.end121:                                        ; preds = %if.end117
  %69 = load i32, ptr %bits, align 4, !dbg !306
  %add122 = add nsw i32 %69, 7, !dbg !307
  %div123 = sdiv i32 %add122, 8, !dbg !308
  %conv124 = sext i32 %div123 to i64, !dbg !309
  store i64 %conv124, ptr %bytes, align 8, !dbg !310
  %70 = load i64, ptr %bytes, align 8, !dbg !311
  %71 = load i64, ptr %size.addr, align 8, !dbg !313
  %cmp125 = icmp ugt i64 %70, %71, !dbg !314
  br i1 %cmp125, label %if.then127, label %if.end128, !dbg !314

if.then127:                                       ; preds = %if.end121
  br label %emsgsize, !dbg !315

if.end128:                                        ; preds = %if.end121
  %72 = load ptr, ptr %dst.addr, align 8, !dbg !316
  %arraydecay129 = getelementptr inbounds [16 x i8], ptr %tmp, i64 0, i64 0, !dbg !316
  %73 = load i64, ptr %bytes, align 8, !dbg !316
  %74 = load ptr, ptr %dst.addr, align 8, !dbg !316
  %75 = call i64 @llvm.objectsize.i64.p0(ptr %74, i1 false, i1 true, i1 false), !dbg !316
  %call130 = call ptr @__memcpy_chk(ptr noundef %72, ptr noundef %arraydecay129, i64 noundef %73, i64 noundef %75) #5, !dbg !316
  %76 = load i32, ptr %bits, align 4, !dbg !317
  store i32 %76, ptr %retval, align 4, !dbg !318
  br label %return, !dbg !318

enoent:                                           ; preds = %if.then120, %if.then105, %if.then74, %if.end68, %if.then35, %if.then30, %if.then22, %if.then5
    #dbg_label(!319, !320)
  %call131 = call ptr @__error(), !dbg !321
  store i32 2, ptr %call131, align 4, !dbg !321
  store i32 -1, ptr %retval, align 4, !dbg !322
  br label %return, !dbg !322

emsgsize:                                         ; preds = %if.then127
    #dbg_label(!323, !324)
  %call132 = call ptr @__error(), !dbg !325
  store i32 40, ptr %call132, align 4, !dbg !325
  store i32 -1, ptr %retval, align 4, !dbg !326
  br label %return, !dbg !326

return:                                           ; preds = %emsgsize, %enoent, %if.end128, %if.then41
  %77 = load i32, ptr %retval, align 4, !dbg !327
  ret i32 %77, !dbg !327
}

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #1

; Function Attrs: nounwind
declare ptr @strchr(ptr noundef, i32 noundef) #2

declare i32 @aresx_sztoui(i64 noundef) #3

declare i32 @getv4(ptr noundef, ptr noundef, ptr noundef) #3

declare i32 @getbits(ptr noundef, ptr noundef) #3

; Function Attrs: nounwind
declare ptr @__memcpy_chk(ptr noundef, ptr noundef, i64 noundef, i64 noundef) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.objectsize.i64.p0(ptr, i1 immarg, i1 immarg, i1 immarg) #4

declare ptr @__error() #3

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { nocallback nofree nounwind willreturn memory(argmem: write) }
attributes #2 = { nounwind "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #4 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #5 = { nounwind }

!llvm.module.flags = !{!27, !28, !29, !30, !31, !32, !33}
!llvm.dbg.cu = !{!17}
!llvm.ident = !{!34}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "xdigits_l", scope: !2, file: !3, line: 17, type: !23, isLocal: true, isDefinition: true)
!2 = distinct !DISubprogram(name: "inet_net_pton_ipv6", scope: !3, file: !3, line: 15, type: !4, scopeLine: 16, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !26)
!3 = !DIFile(filename: "cares_inet_net_pton_ipv6_v1190.c", directory: ".", checksumkind: CSK_MD5, checksum: "d5d40840b34d9f1f482d371c42cf12ff")
!4 = !DISubroutineType(types: !5)
!5 = !{!6, !7, !10, !12}
!6 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!7 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !8, size: 64)
!8 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !9)
!9 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!10 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !11, size: 64)
!11 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!12 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !13, line: 50, baseType: !14)
!13 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "f7981334d28e0c246f35cd24042aa2a4")
!14 = !DIDerivedType(tag: DW_TAG_typedef, name: "__darwin_size_t", file: !15, line: 87, baseType: !16)
!15 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/arm/_types.h", directory: "", checksumkind: CSK_MD5, checksum: "b270144f57ae258d0ce80b8f87be068c")
!16 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!17 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !18, globals: !20, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!18 = !{!19, !11}
!19 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!20 = !{!0, !21}
!21 = !DIGlobalVariableExpression(var: !22, expr: !DIExpression())
!22 = distinct !DIGlobalVariable(name: "xdigits_u", scope: !2, file: !3, line: 18, type: !23, isLocal: true, isDefinition: true)
!23 = !DICompositeType(tag: DW_TAG_array_type, baseType: !8, size: 136, elements: !24)
!24 = !{!25}
!25 = !DISubrange(count: 17)
!26 = !{}
!27 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!28 = !{i32 7, !"Dwarf Version", i32 5}
!29 = !{i32 2, !"Debug Info Version", i32 3}
!30 = !{i32 1, !"wchar_size", i32 4}
!31 = !{i32 8, !"PIC Level", i32 2}
!32 = !{i32 7, !"uwtable", i32 1}
!33 = !{i32 7, !"frame-pointer", i32 1}
!34 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!35 = !DILocalVariable(name: "src", arg: 1, scope: !2, file: !3, line: 15, type: !7)
!36 = !DILocation(line: 15, column: 32, scope: !2)
!37 = !DILocalVariable(name: "dst", arg: 2, scope: !2, file: !3, line: 15, type: !10)
!38 = !DILocation(line: 15, column: 52, scope: !2)
!39 = !DILocalVariable(name: "size", arg: 3, scope: !2, file: !3, line: 15, type: !12)
!40 = !DILocation(line: 15, column: 64, scope: !2)
!41 = !DILocalVariable(name: "tmp", scope: !2, file: !3, line: 19, type: !42)
!42 = !DICompositeType(tag: DW_TAG_array_type, baseType: !11, size: 128, elements: !43)
!43 = !{!44}
!44 = !DISubrange(count: 16)
!45 = !DILocation(line: 19, column: 17, scope: !2)
!46 = !DILocalVariable(name: "tp", scope: !2, file: !3, line: 19, type: !10)
!47 = !DILocation(line: 19, column: 37, scope: !2)
!48 = !DILocalVariable(name: "endp", scope: !2, file: !3, line: 19, type: !10)
!49 = !DILocation(line: 19, column: 42, scope: !2)
!50 = !DILocalVariable(name: "colonp", scope: !2, file: !3, line: 19, type: !10)
!51 = !DILocation(line: 19, column: 49, scope: !2)
!52 = !DILocalVariable(name: "xdigits", scope: !2, file: !3, line: 20, type: !7)
!53 = !DILocation(line: 20, column: 15, scope: !2)
!54 = !DILocalVariable(name: "curtok", scope: !2, file: !3, line: 20, type: !7)
!55 = !DILocation(line: 20, column: 25, scope: !2)
!56 = !DILocalVariable(name: "ch", scope: !2, file: !3, line: 21, type: !6)
!57 = !DILocation(line: 21, column: 7, scope: !2)
!58 = !DILocalVariable(name: "saw_xdigit", scope: !2, file: !3, line: 21, type: !6)
!59 = !DILocation(line: 21, column: 11, scope: !2)
!60 = !DILocalVariable(name: "val", scope: !2, file: !3, line: 22, type: !61)
!61 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!62 = !DILocation(line: 22, column: 16, scope: !2)
!63 = !DILocalVariable(name: "digits", scope: !2, file: !3, line: 23, type: !6)
!64 = !DILocation(line: 23, column: 7, scope: !2)
!65 = !DILocalVariable(name: "bits", scope: !2, file: !3, line: 24, type: !6)
!66 = !DILocation(line: 24, column: 7, scope: !2)
!67 = !DILocalVariable(name: "bytes", scope: !2, file: !3, line: 25, type: !12)
!68 = !DILocation(line: 25, column: 10, scope: !2)
!69 = !DILocalVariable(name: "words", scope: !2, file: !3, line: 26, type: !6)
!70 = !DILocation(line: 26, column: 7, scope: !2)
!71 = !DILocalVariable(name: "ipv4", scope: !2, file: !3, line: 27, type: !6)
!72 = !DILocation(line: 27, column: 7, scope: !2)
!73 = !DILocation(line: 29, column: 3, scope: !2)
!74 = !DILocation(line: 30, column: 10, scope: !2)
!75 = !DILocation(line: 30, column: 13, scope: !2)
!76 = !DILocation(line: 30, column: 8, scope: !2)
!77 = !DILocation(line: 31, column: 10, scope: !2)
!78 = !DILocation(line: 33, column: 8, scope: !79)
!79 = distinct !DILexicalBlock(scope: !2, file: !3, line: 33, column: 7)
!80 = !DILocation(line: 33, column: 7, scope: !79)
!81 = !DILocation(line: 33, column: 12, scope: !79)
!82 = !DILocation(line: 34, column: 10, scope: !83)
!83 = distinct !DILexicalBlock(scope: !79, file: !3, line: 34, column: 9)
!84 = !DILocation(line: 34, column: 9, scope: !83)
!85 = !DILocation(line: 34, column: 16, scope: !83)
!86 = !DILocation(line: 35, column: 7, scope: !83)
!87 = !DILocation(line: 34, column: 19, scope: !83)
!88 = !DILocation(line: 36, column: 12, scope: !2)
!89 = !DILocation(line: 36, column: 10, scope: !2)
!90 = !DILocation(line: 37, column: 14, scope: !2)
!91 = !DILocation(line: 38, column: 7, scope: !2)
!92 = !DILocation(line: 39, column: 10, scope: !2)
!93 = !DILocation(line: 40, column: 8, scope: !2)
!94 = !DILocation(line: 41, column: 8, scope: !2)
!95 = !DILocation(line: 42, column: 3, scope: !2)
!96 = !DILocation(line: 42, column: 20, scope: !2)
!97 = !DILocation(line: 42, column: 16, scope: !2)
!98 = !DILocation(line: 42, column: 14, scope: !2)
!99 = !DILocation(line: 42, column: 24, scope: !2)
!100 = !DILocalVariable(name: "pch", scope: !101, file: !3, line: 43, type: !7)
!101 = distinct !DILexicalBlock(scope: !2, file: !3, line: 42, column: 33)
!102 = !DILocation(line: 43, column: 17, scope: !101)
!103 = !DILocation(line: 45, column: 32, scope: !104)
!104 = distinct !DILexicalBlock(scope: !101, file: !3, line: 45, column: 9)
!105 = !DILocation(line: 45, column: 46, scope: !104)
!106 = !DILocation(line: 45, column: 16, scope: !104)
!107 = !DILocation(line: 45, column: 14, scope: !104)
!108 = !DILocation(line: 45, column: 51, scope: !104)
!109 = !DILocation(line: 46, column: 29, scope: !104)
!110 = !DILocation(line: 46, column: 43, scope: !104)
!111 = !DILocation(line: 46, column: 13, scope: !104)
!112 = !DILocation(line: 46, column: 11, scope: !104)
!113 = !DILocation(line: 46, column: 7, scope: !104)
!114 = !DILocation(line: 47, column: 9, scope: !115)
!115 = distinct !DILexicalBlock(scope: !101, file: !3, line: 47, column: 9)
!116 = !DILocation(line: 47, column: 13, scope: !115)
!117 = !DILocation(line: 48, column: 11, scope: !118)
!118 = distinct !DILexicalBlock(scope: !115, file: !3, line: 47, column: 22)
!119 = !DILocation(line: 49, column: 27, scope: !118)
!120 = !DILocation(line: 49, column: 33, scope: !118)
!121 = !DILocation(line: 49, column: 31, scope: !118)
!122 = !DILocation(line: 49, column: 14, scope: !118)
!123 = !DILocation(line: 49, column: 11, scope: !118)
!124 = !DILocation(line: 50, column: 11, scope: !125)
!125 = distinct !DILexicalBlock(scope: !118, file: !3, line: 50, column: 11)
!126 = !DILocation(line: 50, column: 20, scope: !125)
!127 = !DILocation(line: 51, column: 9, scope: !125)
!128 = !DILocation(line: 52, column: 18, scope: !118)
!129 = !DILocation(line: 53, column: 7, scope: !118)
!130 = distinct !{!130, !95, !131, !132}
!131 = !DILocation(line: 83, column: 3, scope: !2)
!132 = !{!"llvm.loop.mustprogress"}
!133 = !DILocation(line: 55, column: 9, scope: !134)
!134 = distinct !DILexicalBlock(scope: !101, file: !3, line: 55, column: 9)
!135 = !DILocation(line: 55, column: 12, scope: !134)
!136 = !DILocation(line: 56, column: 16, scope: !137)
!137 = distinct !DILexicalBlock(scope: !134, file: !3, line: 55, column: 20)
!138 = !DILocation(line: 56, column: 14, scope: !137)
!139 = !DILocation(line: 57, column: 12, scope: !140)
!140 = distinct !DILexicalBlock(scope: !137, file: !3, line: 57, column: 11)
!141 = !DILocation(line: 57, column: 11, scope: !140)
!142 = !DILocation(line: 58, column: 13, scope: !143)
!143 = distinct !DILexicalBlock(scope: !144, file: !3, line: 58, column: 13)
!144 = distinct !DILexicalBlock(scope: !140, file: !3, line: 57, column: 24)
!145 = !DILocation(line: 59, column: 11, scope: !143)
!146 = !DILocation(line: 60, column: 18, scope: !144)
!147 = !DILocation(line: 60, column: 16, scope: !144)
!148 = !DILocation(line: 61, column: 9, scope: !144)
!149 = !DILocation(line: 62, column: 19, scope: !150)
!150 = distinct !DILexicalBlock(scope: !140, file: !3, line: 62, column: 18)
!151 = !DILocation(line: 62, column: 18, scope: !150)
!152 = !DILocation(line: 62, column: 23, scope: !150)
!153 = !DILocation(line: 63, column: 9, scope: !150)
!154 = !DILocation(line: 64, column: 11, scope: !155)
!155 = distinct !DILexicalBlock(scope: !137, file: !3, line: 64, column: 11)
!156 = !DILocation(line: 64, column: 14, scope: !155)
!157 = !DILocation(line: 64, column: 29, scope: !155)
!158 = !DILocation(line: 64, column: 27, scope: !155)
!159 = !DILocation(line: 65, column: 9, scope: !155)
!160 = !DILocation(line: 66, column: 32, scope: !137)
!161 = !DILocation(line: 66, column: 36, scope: !137)
!162 = !DILocation(line: 66, column: 42, scope: !137)
!163 = !DILocation(line: 66, column: 15, scope: !137)
!164 = !DILocation(line: 66, column: 10, scope: !137)
!165 = !DILocation(line: 66, column: 13, scope: !137)
!166 = !DILocation(line: 67, column: 31, scope: !137)
!167 = !DILocation(line: 67, column: 35, scope: !137)
!168 = !DILocation(line: 67, column: 15, scope: !137)
!169 = !DILocation(line: 67, column: 10, scope: !137)
!170 = !DILocation(line: 67, column: 13, scope: !137)
!171 = !DILocation(line: 68, column: 18, scope: !137)
!172 = !DILocation(line: 69, column: 14, scope: !137)
!173 = !DILocation(line: 70, column: 11, scope: !137)
!174 = !DILocation(line: 71, column: 7, scope: !137)
!175 = !DILocation(line: 73, column: 9, scope: !176)
!176 = distinct !DILexicalBlock(scope: !101, file: !3, line: 73, column: 9)
!177 = !DILocation(line: 73, column: 12, scope: !176)
!178 = !DILocation(line: 73, column: 19, scope: !176)
!179 = !DILocation(line: 73, column: 24, scope: !176)
!180 = !DILocation(line: 73, column: 27, scope: !176)
!181 = !DILocation(line: 73, column: 45, scope: !176)
!182 = !DILocation(line: 73, column: 42, scope: !176)
!183 = !DILocation(line: 73, column: 51, scope: !176)
!184 = !DILocation(line: 74, column: 15, scope: !176)
!185 = !DILocation(line: 74, column: 23, scope: !176)
!186 = !DILocation(line: 74, column: 9, scope: !176)
!187 = !DILocation(line: 74, column: 34, scope: !176)
!188 = !DILocation(line: 75, column: 10, scope: !189)
!189 = distinct !DILexicalBlock(scope: !176, file: !3, line: 74, column: 39)
!190 = !DILocation(line: 76, column: 18, scope: !189)
!191 = !DILocation(line: 77, column: 12, scope: !189)
!192 = !DILocation(line: 78, column: 7, scope: !189)
!193 = !DILocation(line: 80, column: 9, scope: !194)
!194 = distinct !DILexicalBlock(scope: !101, file: !3, line: 80, column: 9)
!195 = !DILocation(line: 80, column: 12, scope: !194)
!196 = !DILocation(line: 80, column: 19, scope: !194)
!197 = !DILocation(line: 80, column: 30, scope: !194)
!198 = !DILocation(line: 80, column: 22, scope: !194)
!199 = !DILocation(line: 80, column: 42, scope: !194)
!200 = !DILocation(line: 81, column: 7, scope: !194)
!201 = !DILocation(line: 82, column: 5, scope: !101)
!202 = !DILocation(line: 84, column: 7, scope: !203)
!203 = distinct !DILexicalBlock(scope: !2, file: !3, line: 84, column: 7)
!204 = !DILocation(line: 85, column: 9, scope: !205)
!205 = distinct !DILexicalBlock(scope: !206, file: !3, line: 85, column: 9)
!206 = distinct !DILexicalBlock(scope: !203, file: !3, line: 84, column: 19)
!207 = !DILocation(line: 85, column: 12, scope: !205)
!208 = !DILocation(line: 85, column: 27, scope: !205)
!209 = !DILocation(line: 85, column: 25, scope: !205)
!210 = !DILocation(line: 86, column: 7, scope: !205)
!211 = !DILocation(line: 87, column: 30, scope: !206)
!212 = !DILocation(line: 87, column: 34, scope: !206)
!213 = !DILocation(line: 87, column: 40, scope: !206)
!214 = !DILocation(line: 87, column: 13, scope: !206)
!215 = !DILocation(line: 87, column: 8, scope: !206)
!216 = !DILocation(line: 87, column: 11, scope: !206)
!217 = !DILocation(line: 88, column: 29, scope: !206)
!218 = !DILocation(line: 88, column: 33, scope: !206)
!219 = !DILocation(line: 88, column: 13, scope: !206)
!220 = !DILocation(line: 88, column: 8, scope: !206)
!221 = !DILocation(line: 88, column: 11, scope: !206)
!222 = !DILocation(line: 89, column: 3, scope: !206)
!223 = !DILocation(line: 90, column: 7, scope: !224)
!224 = distinct !DILexicalBlock(scope: !2, file: !3, line: 90, column: 7)
!225 = !DILocation(line: 90, column: 12, scope: !224)
!226 = !DILocation(line: 91, column: 10, scope: !224)
!227 = !DILocation(line: 91, column: 5, scope: !224)
!228 = !DILocation(line: 93, column: 12, scope: !2)
!229 = !DILocation(line: 93, column: 17, scope: !2)
!230 = !DILocation(line: 93, column: 23, scope: !2)
!231 = !DILocation(line: 93, column: 9, scope: !2)
!232 = !DILocation(line: 94, column: 7, scope: !233)
!233 = distinct !DILexicalBlock(scope: !2, file: !3, line: 94, column: 7)
!234 = !DILocation(line: 94, column: 13, scope: !233)
!235 = !DILocation(line: 95, column: 11, scope: !233)
!236 = !DILocation(line: 95, column: 5, scope: !233)
!237 = !DILocation(line: 96, column: 7, scope: !238)
!238 = distinct !DILexicalBlock(scope: !2, file: !3, line: 96, column: 7)
!239 = !DILocation(line: 97, column: 11, scope: !238)
!240 = !DILocation(line: 97, column: 5, scope: !238)
!241 = !DILocation(line: 98, column: 11, scope: !2)
!242 = !DILocation(line: 98, column: 21, scope: !2)
!243 = !DILocation(line: 98, column: 19, scope: !2)
!244 = !DILocation(line: 98, column: 15, scope: !2)
!245 = !DILocation(line: 98, column: 8, scope: !2)
!246 = !DILocation(line: 100, column: 7, scope: !247)
!247 = distinct !DILexicalBlock(scope: !2, file: !3, line: 100, column: 7)
!248 = !DILocation(line: 100, column: 14, scope: !247)
!249 = !DILocalVariable(name: "n", scope: !250, file: !3, line: 105, type: !251)
!250 = distinct !DILexicalBlock(scope: !247, file: !3, line: 100, column: 23)
!251 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !252)
!252 = !DIDerivedType(tag: DW_TAG_typedef, name: "ares_ssize_t", file: !3, line: 5, baseType: !253)
!253 = !DIDerivedType(tag: DW_TAG_typedef, name: "ssize_t", file: !254, line: 31, baseType: !255)
!254 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_ssize_t.h", directory: "", checksumkind: CSK_MD5, checksum: "9b4f5bef81dd94a882775a3ce650ab9c")
!255 = !DIDerivedType(tag: DW_TAG_typedef, name: "__darwin_ssize_t", file: !15, line: 118, baseType: !256)
!256 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!257 = !DILocation(line: 105, column: 24, scope: !250)
!258 = !DILocation(line: 105, column: 28, scope: !250)
!259 = !DILocation(line: 105, column: 33, scope: !250)
!260 = !DILocation(line: 105, column: 31, scope: !250)
!261 = !DILocalVariable(name: "i", scope: !250, file: !3, line: 106, type: !252)
!262 = !DILocation(line: 106, column: 18, scope: !250)
!263 = !DILocation(line: 108, column: 9, scope: !264)
!264 = distinct !DILexicalBlock(scope: !250, file: !3, line: 108, column: 9)
!265 = !DILocation(line: 108, column: 15, scope: !264)
!266 = !DILocation(line: 108, column: 12, scope: !264)
!267 = !DILocation(line: 109, column: 7, scope: !264)
!268 = !DILocation(line: 110, column: 12, scope: !269)
!269 = distinct !DILexicalBlock(scope: !250, file: !3, line: 110, column: 5)
!270 = !DILocation(line: 110, column: 10, scope: !269)
!271 = !DILocation(line: 110, column: 17, scope: !272)
!272 = distinct !DILexicalBlock(scope: !269, file: !3, line: 110, column: 5)
!273 = !DILocation(line: 110, column: 22, scope: !272)
!274 = !DILocation(line: 110, column: 19, scope: !272)
!275 = !DILocation(line: 110, column: 5, scope: !269)
!276 = !DILocation(line: 111, column: 23, scope: !277)
!277 = distinct !DILexicalBlock(scope: !272, file: !3, line: 110, column: 30)
!278 = !DILocation(line: 111, column: 32, scope: !277)
!279 = !DILocation(line: 111, column: 30, scope: !277)
!280 = !DILocation(line: 111, column: 36, scope: !277)
!281 = !DILocation(line: 111, column: 34, scope: !277)
!282 = !DILocation(line: 111, column: 21, scope: !277)
!283 = !DILocation(line: 111, column: 9, scope: !277)
!284 = !DILocation(line: 111, column: 16, scope: !277)
!285 = !DILocation(line: 111, column: 14, scope: !277)
!286 = !DILocation(line: 111, column: 19, scope: !277)
!287 = !DILocation(line: 112, column: 9, scope: !277)
!288 = !DILocation(line: 112, column: 18, scope: !277)
!289 = !DILocation(line: 112, column: 16, scope: !277)
!290 = !DILocation(line: 112, column: 22, scope: !277)
!291 = !DILocation(line: 112, column: 20, scope: !277)
!292 = !DILocation(line: 112, column: 25, scope: !277)
!293 = !DILocation(line: 113, column: 5, scope: !277)
!294 = !DILocation(line: 110, column: 26, scope: !272)
!295 = !DILocation(line: 110, column: 5, scope: !272)
!296 = distinct !{!296, !275, !297, !132}
!297 = !DILocation(line: 113, column: 5, scope: !269)
!298 = !DILocation(line: 114, column: 10, scope: !250)
!299 = !DILocation(line: 114, column: 8, scope: !250)
!300 = !DILocation(line: 115, column: 3, scope: !250)
!301 = !DILocation(line: 116, column: 7, scope: !302)
!302 = distinct !DILexicalBlock(scope: !2, file: !3, line: 116, column: 7)
!303 = !DILocation(line: 116, column: 13, scope: !302)
!304 = !DILocation(line: 116, column: 10, scope: !302)
!305 = !DILocation(line: 117, column: 5, scope: !302)
!306 = !DILocation(line: 119, column: 12, scope: !2)
!307 = !DILocation(line: 119, column: 17, scope: !2)
!308 = !DILocation(line: 119, column: 22, scope: !2)
!309 = !DILocation(line: 119, column: 11, scope: !2)
!310 = !DILocation(line: 119, column: 9, scope: !2)
!311 = !DILocation(line: 120, column: 7, scope: !312)
!312 = distinct !DILexicalBlock(scope: !2, file: !3, line: 120, column: 7)
!313 = !DILocation(line: 120, column: 15, scope: !312)
!314 = !DILocation(line: 120, column: 13, scope: !312)
!315 = !DILocation(line: 121, column: 5, scope: !312)
!316 = !DILocation(line: 122, column: 3, scope: !2)
!317 = !DILocation(line: 123, column: 11, scope: !2)
!318 = !DILocation(line: 123, column: 3, scope: !2)
!319 = !DILabel(scope: !2, name: "enoent", file: !3, line: 125, column: 3)
!320 = !DILocation(line: 125, column: 3, scope: !2)
!321 = !DILocation(line: 126, column: 3, scope: !2)
!322 = !DILocation(line: 127, column: 3, scope: !2)
!323 = !DILabel(scope: !2, name: "emsgsize", file: !3, line: 129, column: 3)
!324 = !DILocation(line: 129, column: 3, scope: !2)
!325 = !DILocation(line: 130, column: 3, scope: !2)
!326 = !DILocation(line: 131, column: 3, scope: !2)
!327 = !DILocation(line: 132, column: 1, scope: !2)
