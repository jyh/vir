; ModuleID = 'cares_create_query_w.c'
source_filename = "cares_create_query_w.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @ares_create_query(ptr noundef %name, i32 noundef %dnsclass, i32 noundef %type, i16 noundef zeroext %id, i32 noundef %rd, ptr noundef %bufp, ptr noundef %buflenp, i32 noundef %max_udp_size) #0 !dbg !82 {
entry:
  %retval = alloca i32, align 4
  %name.addr = alloca ptr, align 8
  %dnsclass.addr = alloca i32, align 4
  %type.addr = alloca i32, align 4
  %id.addr = alloca i16, align 2
  %rd.addr = alloca i32, align 4
  %bufp.addr = alloca ptr, align 8
  %buflenp.addr = alloca ptr, align 8
  %max_udp_size.addr = alloca i32, align 4
  %len = alloca i64, align 8
  %q = alloca ptr, align 8
  %p = alloca ptr, align 8
  %buflen = alloca i64, align 8
  %buf = alloca ptr, align 8
  %w6 = alloca i64, align 8
  %w6137 = alloca i64, align 8
  store ptr %name, ptr %name.addr, align 8
    #dbg_declare(ptr %name.addr, !93, !DIExpression(), !94)
  store i32 %dnsclass, ptr %dnsclass.addr, align 4
    #dbg_declare(ptr %dnsclass.addr, !95, !DIExpression(), !96)
  store i32 %type, ptr %type.addr, align 4
    #dbg_declare(ptr %type.addr, !97, !DIExpression(), !98)
  store i16 %id, ptr %id.addr, align 2
    #dbg_declare(ptr %id.addr, !99, !DIExpression(), !100)
  store i32 %rd, ptr %rd.addr, align 4
    #dbg_declare(ptr %rd.addr, !101, !DIExpression(), !102)
  store ptr %bufp, ptr %bufp.addr, align 8
    #dbg_declare(ptr %bufp.addr, !103, !DIExpression(), !104)
  store ptr %buflenp, ptr %buflenp.addr, align 8
    #dbg_declare(ptr %buflenp.addr, !105, !DIExpression(), !106)
  store i32 %max_udp_size, ptr %max_udp_size.addr, align 4
    #dbg_declare(ptr %max_udp_size.addr, !107, !DIExpression(), !108)
    #dbg_declare(ptr %len, !109, !DIExpression(), !115)
    #dbg_declare(ptr %q, !116, !DIExpression(), !117)
    #dbg_declare(ptr %p, !118, !DIExpression(), !119)
    #dbg_declare(ptr %buflen, !120, !DIExpression(), !121)
    #dbg_declare(ptr %buf, !122, !DIExpression(), !123)
  %0 = load ptr, ptr %buflenp.addr, align 8, !dbg !124
  store i32 0, ptr %0, align 4, !dbg !125
  %1 = load ptr, ptr %bufp.addr, align 8, !dbg !126
  store ptr null, ptr %1, align 8, !dbg !127
  store i64 0, ptr %len, align 8, !dbg !128
  br label %for.cond, !dbg !130

for.cond:                                         ; preds = %for.inc, %entry
  %2 = load ptr, ptr %name.addr, align 8, !dbg !131
  %3 = load i64, ptr %len, align 8, !dbg !133
  %arrayidx = getelementptr inbounds nuw i8, ptr %2, i64 %3, !dbg !131
  %4 = load i8, ptr %arrayidx, align 1, !dbg !131
  %tobool = icmp ne i8 %4, 0, !dbg !134
  br i1 %tobool, label %for.body, label %for.end, !dbg !134

for.body:                                         ; preds = %for.cond
  br label %for.inc, !dbg !134

for.inc:                                          ; preds = %for.body
  %5 = load i64, ptr %len, align 8, !dbg !135
  %inc = add i64 %5, 1, !dbg !135
  store i64 %inc, ptr %len, align 8, !dbg !135
  br label %for.cond, !dbg !136, !llvm.loop !137

for.end:                                          ; preds = %for.cond
  %6 = load i64, ptr %len, align 8, !dbg !140
  %add = add i64 %6, 2, !dbg !141
  %add1 = add i64 %add, 12, !dbg !142
  %add2 = add i64 %add1, 4, !dbg !143
  %7 = load i32, ptr %max_udp_size.addr, align 4, !dbg !144
  %tobool3 = icmp ne i32 %7, 0, !dbg !144
  %8 = zext i1 %tobool3 to i64, !dbg !144
  %cond = select i1 %tobool3, i32 11, i32 0, !dbg !144
  %conv = sext i32 %cond to i64, !dbg !145
  %add4 = add i64 %add2, %conv, !dbg !146
  store i64 %add4, ptr %len, align 8, !dbg !147
  %9 = load i64, ptr %len, align 8, !dbg !148
  %call = call ptr @malloc(i64 noundef %9) #3, !dbg !149
  store ptr %call, ptr %buf, align 8, !dbg !150
  %10 = load ptr, ptr %buf, align 8, !dbg !151
  %tobool5 = icmp ne ptr %10, null, !dbg !151
  br i1 %tobool5, label %if.end, label %if.then, !dbg !153

if.then:                                          ; preds = %for.end
  store i32 15, ptr %retval, align 4, !dbg !154
  br label %return, !dbg !154

if.end:                                           ; preds = %for.end
  %11 = load ptr, ptr %buf, align 8, !dbg !155
  store ptr %11, ptr %q, align 8, !dbg !156
    #dbg_declare(ptr %w6, !157, !DIExpression(), !159)
  store i64 0, ptr %w6, align 8, !dbg !159
  br label %for.cond6, !dbg !160

for.cond6:                                        ; preds = %for.inc10, %if.end
  %12 = load i64, ptr %w6, align 8, !dbg !161
  %cmp = icmp ult i64 %12, 12, !dbg !163
  br i1 %cmp, label %for.body8, label %for.end12, !dbg !164

for.body8:                                        ; preds = %for.cond6
  %13 = load ptr, ptr %q, align 8, !dbg !165
  %14 = load i64, ptr %w6, align 8, !dbg !166
  %arrayidx9 = getelementptr inbounds nuw i8, ptr %13, i64 %14, !dbg !165
  store i8 0, ptr %arrayidx9, align 1, !dbg !167
  br label %for.inc10, !dbg !165

for.inc10:                                        ; preds = %for.body8
  %15 = load i64, ptr %w6, align 8, !dbg !168
  %inc11 = add i64 %15, 1, !dbg !168
  store i64 %inc11, ptr %w6, align 8, !dbg !168
  br label %for.cond6, !dbg !169, !llvm.loop !170

for.end12:                                        ; preds = %for.cond6
  %16 = load i16, ptr %id.addr, align 2, !dbg !172
  %conv13 = zext i16 %16 to i32, !dbg !172
  %shr = ashr i32 %conv13, 8, !dbg !172
  %and = and i32 %shr, 255, !dbg !172
  %conv14 = trunc i32 %and to i8, !dbg !172
  %17 = load ptr, ptr %q, align 8, !dbg !172
  %arrayidx15 = getelementptr inbounds i8, ptr %17, i64 0, !dbg !172
  store i8 %conv14, ptr %arrayidx15, align 1, !dbg !172
  %18 = load i16, ptr %id.addr, align 2, !dbg !172
  %conv16 = zext i16 %18 to i32, !dbg !172
  %and17 = and i32 %conv16, 255, !dbg !172
  %conv18 = trunc i32 %and17 to i8, !dbg !172
  %19 = load ptr, ptr %q, align 8, !dbg !172
  %arrayidx19 = getelementptr inbounds i8, ptr %19, i64 1, !dbg !172
  store i8 %conv18, ptr %arrayidx19, align 1, !dbg !172
  %20 = load ptr, ptr %q, align 8, !dbg !173
  %arrayidx20 = getelementptr inbounds i8, ptr %20, i64 2, !dbg !173
  %21 = load i8, ptr %arrayidx20, align 1, !dbg !173
  %conv21 = zext i8 %21 to i32, !dbg !173
  %or = or i32 %conv21, 0, !dbg !173
  %conv22 = trunc i32 %or to i8, !dbg !173
  store i8 %conv22, ptr %arrayidx20, align 1, !dbg !173
  %22 = load i32, ptr %rd.addr, align 4, !dbg !174
  %tobool23 = icmp ne i32 %22, 0, !dbg !174
  br i1 %tobool23, label %if.then24, label %if.else, !dbg !174

if.then24:                                        ; preds = %for.end12
  %23 = load ptr, ptr %q, align 8, !dbg !176
  %arrayidx25 = getelementptr inbounds i8, ptr %23, i64 2, !dbg !176
  %24 = load i8, ptr %arrayidx25, align 1, !dbg !176
  %conv26 = zext i8 %24 to i32, !dbg !176
  %or27 = or i32 %conv26, 1, !dbg !176
  %conv28 = trunc i32 %or27 to i8, !dbg !176
  store i8 %conv28, ptr %arrayidx25, align 1, !dbg !176
  br label %if.end33, !dbg !178

if.else:                                          ; preds = %for.end12
  %25 = load ptr, ptr %q, align 8, !dbg !179
  %arrayidx29 = getelementptr inbounds i8, ptr %25, i64 2, !dbg !179
  %26 = load i8, ptr %arrayidx29, align 1, !dbg !179
  %conv30 = zext i8 %26 to i32, !dbg !179
  %or31 = or i32 %conv30, 0, !dbg !179
  %conv32 = trunc i32 %or31 to i8, !dbg !179
  store i8 %conv32, ptr %arrayidx29, align 1, !dbg !179
  br label %if.end33

if.end33:                                         ; preds = %if.else, %if.then24
  %27 = load ptr, ptr %q, align 8, !dbg !181
  %add.ptr = getelementptr inbounds i8, ptr %27, i64 4, !dbg !181
  %arrayidx34 = getelementptr inbounds i8, ptr %add.ptr, i64 0, !dbg !181
  store i8 0, ptr %arrayidx34, align 1, !dbg !181
  %28 = load ptr, ptr %q, align 8, !dbg !181
  %add.ptr35 = getelementptr inbounds i8, ptr %28, i64 4, !dbg !181
  %arrayidx36 = getelementptr inbounds i8, ptr %add.ptr35, i64 1, !dbg !181
  store i8 1, ptr %arrayidx36, align 1, !dbg !181
  %29 = load i32, ptr %max_udp_size.addr, align 4, !dbg !182
  %tobool37 = icmp ne i32 %29, 0, !dbg !182
  br i1 %tobool37, label %if.then38, label %if.end43, !dbg !182

if.then38:                                        ; preds = %if.end33
  %30 = load ptr, ptr %q, align 8, !dbg !184
  %add.ptr39 = getelementptr inbounds i8, ptr %30, i64 10, !dbg !184
  %arrayidx40 = getelementptr inbounds i8, ptr %add.ptr39, i64 0, !dbg !184
  store i8 0, ptr %arrayidx40, align 1, !dbg !184
  %31 = load ptr, ptr %q, align 8, !dbg !184
  %add.ptr41 = getelementptr inbounds i8, ptr %31, i64 10, !dbg !184
  %arrayidx42 = getelementptr inbounds i8, ptr %add.ptr41, i64 1, !dbg !184
  store i8 1, ptr %arrayidx42, align 1, !dbg !184
  br label %if.end43, !dbg !186

if.end43:                                         ; preds = %if.then38, %if.end33
  %32 = load ptr, ptr %name.addr, align 8, !dbg !187
  %arrayidx44 = getelementptr inbounds i8, ptr %32, i64 0, !dbg !187
  %33 = load i8, ptr %arrayidx44, align 1, !dbg !187
  %conv45 = sext i8 %33 to i32, !dbg !187
  %cmp46 = icmp eq i32 %conv45, 46, !dbg !189
  br i1 %cmp46, label %land.lhs.true, label %if.end53, !dbg !190

land.lhs.true:                                    ; preds = %if.end43
  %34 = load ptr, ptr %name.addr, align 8, !dbg !191
  %arrayidx48 = getelementptr inbounds i8, ptr %34, i64 1, !dbg !191
  %35 = load i8, ptr %arrayidx48, align 1, !dbg !191
  %conv49 = sext i8 %35 to i32, !dbg !191
  %cmp50 = icmp eq i32 %conv49, 0, !dbg !192
  br i1 %cmp50, label %if.then52, label %if.end53, !dbg !190

if.then52:                                        ; preds = %land.lhs.true
  %36 = load ptr, ptr %name.addr, align 8, !dbg !193
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %36, i32 1, !dbg !193
  store ptr %incdec.ptr, ptr %name.addr, align 8, !dbg !193
  br label %if.end53, !dbg !194

if.end53:                                         ; preds = %if.then52, %land.lhs.true, %if.end43
  %37 = load ptr, ptr %q, align 8, !dbg !195
  %add.ptr54 = getelementptr inbounds i8, ptr %37, i64 12, !dbg !195
  store ptr %add.ptr54, ptr %q, align 8, !dbg !195
  br label %while.cond, !dbg !196

while.cond:                                       ; preds = %if.end115, %if.end53
  %38 = load ptr, ptr %name.addr, align 8, !dbg !197
  %39 = load i8, ptr %38, align 1, !dbg !198
  %tobool55 = icmp ne i8 %39, 0, !dbg !196
  br i1 %tobool55, label %while.body, label %while.end.loopexit, !dbg !196

while.body:                                       ; preds = %while.cond
  %40 = load ptr, ptr %name.addr, align 8, !dbg !199
  %41 = load i8, ptr %40, align 1, !dbg !202
  %conv56 = sext i8 %41 to i32, !dbg !202
  %cmp57 = icmp eq i32 %conv56, 46, !dbg !203
  br i1 %cmp57, label %if.then59, label %if.end60, !dbg !203

if.then59:                                        ; preds = %while.body
  %42 = load ptr, ptr %buf, align 8, !dbg !204
  call void @free(ptr noundef %42), !dbg !206
  store i32 8, ptr %retval, align 4, !dbg !207
  br label %return, !dbg !207

if.end60:                                         ; preds = %while.body
  store i64 0, ptr %len, align 8, !dbg !208
  %43 = load ptr, ptr %name.addr, align 8, !dbg !209
  store ptr %43, ptr %p, align 8, !dbg !211
  br label %for.cond61, !dbg !212

for.cond61:                                       ; preds = %for.inc80, %if.end60
  %44 = load ptr, ptr %p, align 8, !dbg !213
  %45 = load i8, ptr %44, align 1, !dbg !215
  %conv62 = sext i8 %45 to i32, !dbg !215
  %tobool63 = icmp ne i32 %conv62, 0, !dbg !215
  br i1 %tobool63, label %land.rhs, label %land.end, !dbg !216

land.rhs:                                         ; preds = %for.cond61
  %46 = load ptr, ptr %p, align 8, !dbg !217
  %47 = load i8, ptr %46, align 1, !dbg !218
  %conv64 = sext i8 %47 to i32, !dbg !218
  %cmp65 = icmp ne i32 %conv64, 46, !dbg !219
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond61
  %48 = phi i1 [ false, %for.cond61 ], [ %cmp65, %land.rhs ], !dbg !220
  br i1 %48, label %for.body67, label %for.end82, !dbg !221

for.body67:                                       ; preds = %land.end
  %49 = load ptr, ptr %p, align 8, !dbg !222
  %50 = load i8, ptr %49, align 1, !dbg !225
  %conv68 = sext i8 %50 to i32, !dbg !225
  %cmp69 = icmp eq i32 %conv68, 92, !dbg !226
  br i1 %cmp69, label %land.lhs.true71, label %if.end78, !dbg !227

land.lhs.true71:                                  ; preds = %for.body67
  %51 = load ptr, ptr %p, align 8, !dbg !228
  %add.ptr72 = getelementptr inbounds i8, ptr %51, i64 1, !dbg !229
  %52 = load i8, ptr %add.ptr72, align 1, !dbg !230
  %conv73 = sext i8 %52 to i32, !dbg !230
  %cmp74 = icmp ne i32 %conv73, 0, !dbg !231
  br i1 %cmp74, label %if.then76, label %if.end78, !dbg !227

if.then76:                                        ; preds = %land.lhs.true71
  %53 = load ptr, ptr %p, align 8, !dbg !232
  %incdec.ptr77 = getelementptr inbounds nuw i8, ptr %53, i32 1, !dbg !232
  store ptr %incdec.ptr77, ptr %p, align 8, !dbg !232
  br label %if.end78, !dbg !233

if.end78:                                         ; preds = %if.then76, %land.lhs.true71, %for.body67
  %54 = load i64, ptr %len, align 8, !dbg !234
  %inc79 = add i64 %54, 1, !dbg !234
  store i64 %inc79, ptr %len, align 8, !dbg !234
  br label %for.inc80, !dbg !235

for.inc80:                                        ; preds = %if.end78
  %55 = load ptr, ptr %p, align 8, !dbg !236
  %incdec.ptr81 = getelementptr inbounds nuw i8, ptr %55, i32 1, !dbg !236
  store ptr %incdec.ptr81, ptr %p, align 8, !dbg !236
  br label %for.cond61, !dbg !237, !llvm.loop !238

for.end82:                                        ; preds = %land.end
  %56 = load i64, ptr %len, align 8, !dbg !240
  %cmp83 = icmp ugt i64 %56, 63, !dbg !242
  br i1 %cmp83, label %if.then85, label %if.end86, !dbg !242

if.then85:                                        ; preds = %for.end82
  %57 = load ptr, ptr %buf, align 8, !dbg !243
  call void @free(ptr noundef %57), !dbg !245
  store i32 8, ptr %retval, align 4, !dbg !246
  br label %return, !dbg !246

if.end86:                                         ; preds = %for.end82
  %58 = load i64, ptr %len, align 8, !dbg !247
  %conv87 = trunc i64 %58 to i8, !dbg !248
  %59 = load ptr, ptr %q, align 8, !dbg !249
  %incdec.ptr88 = getelementptr inbounds nuw i8, ptr %59, i32 1, !dbg !249
  store ptr %incdec.ptr88, ptr %q, align 8, !dbg !249
  store i8 %conv87, ptr %59, align 1, !dbg !250
  %60 = load ptr, ptr %name.addr, align 8, !dbg !251
  store ptr %60, ptr %p, align 8, !dbg !253
  br label %for.cond89, !dbg !254

for.cond89:                                       ; preds = %for.inc110, %if.end86
  %61 = load ptr, ptr %p, align 8, !dbg !255
  %62 = load i8, ptr %61, align 1, !dbg !257
  %conv90 = sext i8 %62 to i32, !dbg !257
  %tobool91 = icmp ne i32 %conv90, 0, !dbg !257
  br i1 %tobool91, label %land.rhs92, label %land.end96, !dbg !258

land.rhs92:                                       ; preds = %for.cond89
  %63 = load ptr, ptr %p, align 8, !dbg !259
  %64 = load i8, ptr %63, align 1, !dbg !260
  %conv93 = sext i8 %64 to i32, !dbg !260
  %cmp94 = icmp ne i32 %conv93, 46, !dbg !261
  br label %land.end96

land.end96:                                       ; preds = %land.rhs92, %for.cond89
  %65 = phi i1 [ false, %for.cond89 ], [ %cmp94, %land.rhs92 ], !dbg !262
  br i1 %65, label %for.body97, label %for.end112, !dbg !263

for.body97:                                       ; preds = %land.end96
  %66 = load ptr, ptr %p, align 8, !dbg !264
  %67 = load i8, ptr %66, align 1, !dbg !267
  %conv98 = sext i8 %67 to i32, !dbg !267
  %cmp99 = icmp eq i32 %conv98, 92, !dbg !268
  br i1 %cmp99, label %land.lhs.true101, label %if.end108, !dbg !269

land.lhs.true101:                                 ; preds = %for.body97
  %68 = load ptr, ptr %p, align 8, !dbg !270
  %add.ptr102 = getelementptr inbounds i8, ptr %68, i64 1, !dbg !271
  %69 = load i8, ptr %add.ptr102, align 1, !dbg !272
  %conv103 = sext i8 %69 to i32, !dbg !272
  %cmp104 = icmp ne i32 %conv103, 0, !dbg !273
  br i1 %cmp104, label %if.then106, label %if.end108, !dbg !269

if.then106:                                       ; preds = %land.lhs.true101
  %70 = load ptr, ptr %p, align 8, !dbg !274
  %incdec.ptr107 = getelementptr inbounds nuw i8, ptr %70, i32 1, !dbg !274
  store ptr %incdec.ptr107, ptr %p, align 8, !dbg !274
  br label %if.end108, !dbg !275

if.end108:                                        ; preds = %if.then106, %land.lhs.true101, %for.body97
  %71 = load ptr, ptr %p, align 8, !dbg !276
  %72 = load i8, ptr %71, align 1, !dbg !277
  %73 = load ptr, ptr %q, align 8, !dbg !278
  %incdec.ptr109 = getelementptr inbounds nuw i8, ptr %73, i32 1, !dbg !278
  store ptr %incdec.ptr109, ptr %q, align 8, !dbg !278
  store i8 %72, ptr %73, align 1, !dbg !279
  br label %for.inc110, !dbg !280

for.inc110:                                       ; preds = %if.end108
  %74 = load ptr, ptr %p, align 8, !dbg !281
  %incdec.ptr111 = getelementptr inbounds nuw i8, ptr %74, i32 1, !dbg !281
  store ptr %incdec.ptr111, ptr %p, align 8, !dbg !281
  br label %for.cond89, !dbg !282, !llvm.loop !283

for.end112:                                       ; preds = %land.end96
  %75 = load ptr, ptr %p, align 8, !dbg !285
  %76 = load i8, ptr %75, align 1, !dbg !287
  %tobool113 = icmp ne i8 %76, 0, !dbg !287
  br i1 %tobool113, label %if.end115, label %if.then114, !dbg !288

if.then114:                                       ; preds = %for.end112
  br label %while.end, !dbg !289

if.end115:                                        ; preds = %for.end112
  %77 = load ptr, ptr %p, align 8, !dbg !290
  %add.ptr116 = getelementptr inbounds i8, ptr %77, i64 1, !dbg !291
  store ptr %add.ptr116, ptr %name.addr, align 8, !dbg !292
  br label %while.cond, !dbg !196, !llvm.loop !293

while.end.loopexit:                               ; preds = %while.cond
  br label %while.end, !dbg !295

while.end:                                        ; preds = %while.end.loopexit, %if.then114
  %78 = load ptr, ptr %q, align 8, !dbg !295
  %incdec.ptr117 = getelementptr inbounds nuw i8, ptr %78, i32 1, !dbg !295
  store ptr %incdec.ptr117, ptr %q, align 8, !dbg !295
  store i8 0, ptr %78, align 1, !dbg !296
  %79 = load i32, ptr %type.addr, align 4, !dbg !297
  %shr118 = ashr i32 %79, 8, !dbg !297
  %and119 = and i32 %shr118, 255, !dbg !297
  %conv120 = trunc i32 %and119 to i8, !dbg !297
  %80 = load ptr, ptr %q, align 8, !dbg !297
  %arrayidx121 = getelementptr inbounds i8, ptr %80, i64 0, !dbg !297
  store i8 %conv120, ptr %arrayidx121, align 1, !dbg !297
  %81 = load i32, ptr %type.addr, align 4, !dbg !297
  %and122 = and i32 %81, 255, !dbg !297
  %conv123 = trunc i32 %and122 to i8, !dbg !297
  %82 = load ptr, ptr %q, align 8, !dbg !297
  %arrayidx124 = getelementptr inbounds i8, ptr %82, i64 1, !dbg !297
  store i8 %conv123, ptr %arrayidx124, align 1, !dbg !297
  %83 = load i32, ptr %dnsclass.addr, align 4, !dbg !298
  %shr125 = ashr i32 %83, 8, !dbg !298
  %and126 = and i32 %shr125, 255, !dbg !298
  %conv127 = trunc i32 %and126 to i8, !dbg !298
  %84 = load ptr, ptr %q, align 8, !dbg !298
  %add.ptr128 = getelementptr inbounds i8, ptr %84, i64 2, !dbg !298
  %arrayidx129 = getelementptr inbounds i8, ptr %add.ptr128, i64 0, !dbg !298
  store i8 %conv127, ptr %arrayidx129, align 1, !dbg !298
  %85 = load i32, ptr %dnsclass.addr, align 4, !dbg !298
  %and130 = and i32 %85, 255, !dbg !298
  %conv131 = trunc i32 %and130 to i8, !dbg !298
  %86 = load ptr, ptr %q, align 8, !dbg !298
  %add.ptr132 = getelementptr inbounds i8, ptr %86, i64 2, !dbg !298
  %arrayidx133 = getelementptr inbounds i8, ptr %add.ptr132, i64 1, !dbg !298
  store i8 %conv131, ptr %arrayidx133, align 1, !dbg !298
  %87 = load ptr, ptr %q, align 8, !dbg !299
  %add.ptr134 = getelementptr inbounds i8, ptr %87, i64 4, !dbg !299
  store ptr %add.ptr134, ptr %q, align 8, !dbg !299
  %88 = load i32, ptr %max_udp_size.addr, align 4, !dbg !300
  %tobool135 = icmp ne i32 %88, 0, !dbg !300
  br i1 %tobool135, label %if.then136, label %if.end159, !dbg !300

if.then136:                                       ; preds = %while.end
    #dbg_declare(ptr %w6137, !302, !DIExpression(), !305)
  store i64 0, ptr %w6137, align 8, !dbg !305
  br label %for.cond138, !dbg !306

for.cond138:                                      ; preds = %for.inc143, %if.then136
  %89 = load i64, ptr %w6137, align 8, !dbg !307
  %cmp139 = icmp ult i64 %89, 11, !dbg !309
  br i1 %cmp139, label %for.body141, label %for.end145, !dbg !310

for.body141:                                      ; preds = %for.cond138
  %90 = load ptr, ptr %q, align 8, !dbg !311
  %91 = load i64, ptr %w6137, align 8, !dbg !312
  %arrayidx142 = getelementptr inbounds nuw i8, ptr %90, i64 %91, !dbg !311
  store i8 0, ptr %arrayidx142, align 1, !dbg !313
  br label %for.inc143, !dbg !311

for.inc143:                                       ; preds = %for.body141
  %92 = load i64, ptr %w6137, align 8, !dbg !314
  %inc144 = add i64 %92, 1, !dbg !314
  store i64 %inc144, ptr %w6137, align 8, !dbg !314
  br label %for.cond138, !dbg !315, !llvm.loop !316

for.end145:                                       ; preds = %for.cond138
  %93 = load ptr, ptr %q, align 8, !dbg !318
  %incdec.ptr146 = getelementptr inbounds nuw i8, ptr %93, i32 1, !dbg !318
  store ptr %incdec.ptr146, ptr %q, align 8, !dbg !318
  %94 = load ptr, ptr %q, align 8, !dbg !319
  %arrayidx147 = getelementptr inbounds i8, ptr %94, i64 0, !dbg !319
  store i8 0, ptr %arrayidx147, align 1, !dbg !319
  %95 = load ptr, ptr %q, align 8, !dbg !319
  %arrayidx148 = getelementptr inbounds i8, ptr %95, i64 1, !dbg !319
  store i8 41, ptr %arrayidx148, align 1, !dbg !319
  %96 = load i32, ptr %max_udp_size.addr, align 4, !dbg !320
  %shr149 = ashr i32 %96, 8, !dbg !320
  %and150 = and i32 %shr149, 255, !dbg !320
  %conv151 = trunc i32 %and150 to i8, !dbg !320
  %97 = load ptr, ptr %q, align 8, !dbg !320
  %add.ptr152 = getelementptr inbounds i8, ptr %97, i64 2, !dbg !320
  %arrayidx153 = getelementptr inbounds i8, ptr %add.ptr152, i64 0, !dbg !320
  store i8 %conv151, ptr %arrayidx153, align 1, !dbg !320
  %98 = load i32, ptr %max_udp_size.addr, align 4, !dbg !320
  %and154 = and i32 %98, 255, !dbg !320
  %conv155 = trunc i32 %and154 to i8, !dbg !320
  %99 = load ptr, ptr %q, align 8, !dbg !320
  %add.ptr156 = getelementptr inbounds i8, ptr %99, i64 2, !dbg !320
  %arrayidx157 = getelementptr inbounds i8, ptr %add.ptr156, i64 1, !dbg !320
  store i8 %conv155, ptr %arrayidx157, align 1, !dbg !320
  %100 = load ptr, ptr %q, align 8, !dbg !321
  %add.ptr158 = getelementptr inbounds i8, ptr %100, i64 10, !dbg !321
  store ptr %add.ptr158, ptr %q, align 8, !dbg !321
  br label %if.end159, !dbg !322

if.end159:                                        ; preds = %for.end145, %while.end
  %101 = load ptr, ptr %q, align 8, !dbg !323
  %102 = load ptr, ptr %buf, align 8, !dbg !324
  %sub.ptr.lhs.cast = ptrtoint ptr %101 to i64, !dbg !325
  %sub.ptr.rhs.cast = ptrtoint ptr %102 to i64, !dbg !325
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !325
  store i64 %sub.ptr.sub, ptr %buflen, align 8, !dbg !326
  %103 = load i64, ptr %buflen, align 8, !dbg !327
  %104 = load i32, ptr %max_udp_size.addr, align 4, !dbg !329
  %tobool160 = icmp ne i32 %104, 0, !dbg !329
  %105 = zext i1 %tobool160 to i64, !dbg !329
  %cond161 = select i1 %tobool160, i32 11, i32 0, !dbg !329
  %add162 = add nsw i32 271, %cond161, !dbg !330
  %conv163 = sext i32 %add162 to i64, !dbg !331
  %cmp164 = icmp ugt i64 %103, %conv163, !dbg !332
  br i1 %cmp164, label %if.then166, label %if.end167, !dbg !332

if.then166:                                       ; preds = %if.end159
  %106 = load ptr, ptr %buf, align 8, !dbg !333
  call void @free(ptr noundef %106), !dbg !335
  store i32 8, ptr %retval, align 4, !dbg !336
  br label %return, !dbg !336

if.end167:                                        ; preds = %if.end159
  %107 = load i64, ptr %buflen, align 8, !dbg !337
  %conv168 = trunc i64 %107 to i32, !dbg !338
  %108 = load ptr, ptr %buflenp.addr, align 8, !dbg !339
  store i32 %conv168, ptr %108, align 4, !dbg !340
  %109 = load ptr, ptr %buf, align 8, !dbg !341
  %110 = load ptr, ptr %bufp.addr, align 8, !dbg !342
  store ptr %109, ptr %110, align 8, !dbg !343
  store i32 0, ptr %retval, align 4, !dbg !344
  br label %return, !dbg !344

return:                                           ; preds = %if.end167, %if.then166, %if.then85, %if.then59, %if.then
  %111 = load i32, ptr %retval, align 4, !dbg !345
  ret i32 %111, !dbg !345
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

declare void @free(ptr noundef) #2

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { allocsize(0) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!81}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, enums: !9, retainedTypes: !78, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "cares_create_query_w.c", directory: ".", checksumkind: CSK_MD5, checksum: "8de66fe60c401993035ad70cffa07a4c")
!9 = !{!10, !19}
!10 = !DICompositeType(tag: DW_TAG_enumeration_type, name: "__ns_opcode", file: !8, line: 88, baseType: !11, size: 32, elements: !12)
!11 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!12 = !{!13, !14, !15, !16, !17, !18}
!13 = !DIEnumerator(name: "ns_o_query", value: 0)
!14 = !DIEnumerator(name: "ns_o_iquery", value: 1)
!15 = !DIEnumerator(name: "ns_o_status", value: 2)
!16 = !DIEnumerator(name: "ns_o_notify", value: 4)
!17 = !DIEnumerator(name: "ns_o_update", value: 5)
!18 = !DIEnumerator(name: "ns_o_max", value: 6)
!19 = !DICompositeType(tag: DW_TAG_enumeration_type, name: "__ns_type", file: !8, line: 29, baseType: !11, size: 32, elements: !20)
!20 = !{!21, !22, !23, !24, !25, !26, !27, !28, !29, !30, !31, !32, !33, !34, !35, !36, !37, !38, !39, !40, !41, !42, !43, !44, !45, !46, !47, !48, !49, !50, !51, !52, !53, !54, !55, !56, !57, !58, !59, !60, !61, !62, !63, !64, !65, !66, !67, !68, !69, !70, !71, !72, !73, !74, !75, !76, !77}
!21 = !DIEnumerator(name: "ns_t_invalid", value: 0)
!22 = !DIEnumerator(name: "ns_t_a", value: 1)
!23 = !DIEnumerator(name: "ns_t_ns", value: 2)
!24 = !DIEnumerator(name: "ns_t_md", value: 3)
!25 = !DIEnumerator(name: "ns_t_mf", value: 4)
!26 = !DIEnumerator(name: "ns_t_cname", value: 5)
!27 = !DIEnumerator(name: "ns_t_soa", value: 6)
!28 = !DIEnumerator(name: "ns_t_mb", value: 7)
!29 = !DIEnumerator(name: "ns_t_mg", value: 8)
!30 = !DIEnumerator(name: "ns_t_mr", value: 9)
!31 = !DIEnumerator(name: "ns_t_null", value: 10)
!32 = !DIEnumerator(name: "ns_t_wks", value: 11)
!33 = !DIEnumerator(name: "ns_t_ptr", value: 12)
!34 = !DIEnumerator(name: "ns_t_hinfo", value: 13)
!35 = !DIEnumerator(name: "ns_t_minfo", value: 14)
!36 = !DIEnumerator(name: "ns_t_mx", value: 15)
!37 = !DIEnumerator(name: "ns_t_txt", value: 16)
!38 = !DIEnumerator(name: "ns_t_rp", value: 17)
!39 = !DIEnumerator(name: "ns_t_afsdb", value: 18)
!40 = !DIEnumerator(name: "ns_t_x25", value: 19)
!41 = !DIEnumerator(name: "ns_t_isdn", value: 20)
!42 = !DIEnumerator(name: "ns_t_rt", value: 21)
!43 = !DIEnumerator(name: "ns_t_nsap", value: 22)
!44 = !DIEnumerator(name: "ns_t_nsap_ptr", value: 23)
!45 = !DIEnumerator(name: "ns_t_sig", value: 24)
!46 = !DIEnumerator(name: "ns_t_key", value: 25)
!47 = !DIEnumerator(name: "ns_t_px", value: 26)
!48 = !DIEnumerator(name: "ns_t_gpos", value: 27)
!49 = !DIEnumerator(name: "ns_t_aaaa", value: 28)
!50 = !DIEnumerator(name: "ns_t_loc", value: 29)
!51 = !DIEnumerator(name: "ns_t_nxt", value: 30)
!52 = !DIEnumerator(name: "ns_t_eid", value: 31)
!53 = !DIEnumerator(name: "ns_t_nimloc", value: 32)
!54 = !DIEnumerator(name: "ns_t_srv", value: 33)
!55 = !DIEnumerator(name: "ns_t_atma", value: 34)
!56 = !DIEnumerator(name: "ns_t_naptr", value: 35)
!57 = !DIEnumerator(name: "ns_t_kx", value: 36)
!58 = !DIEnumerator(name: "ns_t_cert", value: 37)
!59 = !DIEnumerator(name: "ns_t_a6", value: 38)
!60 = !DIEnumerator(name: "ns_t_dname", value: 39)
!61 = !DIEnumerator(name: "ns_t_sink", value: 40)
!62 = !DIEnumerator(name: "ns_t_opt", value: 41)
!63 = !DIEnumerator(name: "ns_t_apl", value: 42)
!64 = !DIEnumerator(name: "ns_t_ds", value: 43)
!65 = !DIEnumerator(name: "ns_t_sshfp", value: 44)
!66 = !DIEnumerator(name: "ns_t_rrsig", value: 46)
!67 = !DIEnumerator(name: "ns_t_nsec", value: 47)
!68 = !DIEnumerator(name: "ns_t_dnskey", value: 48)
!69 = !DIEnumerator(name: "ns_t_tkey", value: 249)
!70 = !DIEnumerator(name: "ns_t_tsig", value: 250)
!71 = !DIEnumerator(name: "ns_t_ixfr", value: 251)
!72 = !DIEnumerator(name: "ns_t_axfr", value: 252)
!73 = !DIEnumerator(name: "ns_t_mailb", value: 253)
!74 = !DIEnumerator(name: "ns_t_maila", value: 254)
!75 = !DIEnumerator(name: "ns_t_any", value: 255)
!76 = !DIEnumerator(name: "ns_t_zxfr", value: 256)
!77 = !DIEnumerator(name: "ns_t_max", value: 65536)
!78 = !{!79, !80}
!79 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!80 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!81 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!82 = distinct !DISubprogram(name: "ares_create_query", scope: !8, file: !8, line: 126, type: !83, scopeLine: 129, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !92)
!83 = !DISubroutineType(types: !84)
!84 = !{!80, !85, !80, !80, !88, !80, !89, !91, !80}
!85 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !86, size: 64)
!86 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !87)
!87 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!88 = !DIBasicType(name: "unsigned short", size: 16, encoding: DW_ATE_unsigned)
!89 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !90, size: 64)
!90 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !79, size: 64)
!91 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !80, size: 64)
!92 = !{}
!93 = !DILocalVariable(name: "name", arg: 1, scope: !82, file: !8, line: 126, type: !85)
!94 = !DILocation(line: 126, column: 35, scope: !82)
!95 = !DILocalVariable(name: "dnsclass", arg: 2, scope: !82, file: !8, line: 126, type: !80)
!96 = !DILocation(line: 126, column: 45, scope: !82)
!97 = !DILocalVariable(name: "type", arg: 3, scope: !82, file: !8, line: 126, type: !80)
!98 = !DILocation(line: 126, column: 59, scope: !82)
!99 = !DILocalVariable(name: "id", arg: 4, scope: !82, file: !8, line: 127, type: !88)
!100 = !DILocation(line: 127, column: 38, scope: !82)
!101 = !DILocalVariable(name: "rd", arg: 5, scope: !82, file: !8, line: 127, type: !80)
!102 = !DILocation(line: 127, column: 46, scope: !82)
!103 = !DILocalVariable(name: "bufp", arg: 6, scope: !82, file: !8, line: 127, type: !89)
!104 = !DILocation(line: 127, column: 66, scope: !82)
!105 = !DILocalVariable(name: "buflenp", arg: 7, scope: !82, file: !8, line: 128, type: !91)
!106 = !DILocation(line: 128, column: 28, scope: !82)
!107 = !DILocalVariable(name: "max_udp_size", arg: 8, scope: !82, file: !8, line: 128, type: !80)
!108 = !DILocation(line: 128, column: 41, scope: !82)
!109 = !DILocalVariable(name: "len", scope: !82, file: !8, line: 130, type: !110)
!110 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !111, line: 50, baseType: !112)
!111 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "f7981334d28e0c246f35cd24042aa2a4")
!112 = !DIDerivedType(tag: DW_TAG_typedef, name: "__darwin_size_t", file: !113, line: 87, baseType: !114)
!113 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/arm/_types.h", directory: "", checksumkind: CSK_MD5, checksum: "b270144f57ae258d0ce80b8f87be068c")
!114 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!115 = !DILocation(line: 130, column: 10, scope: !82)
!116 = !DILocalVariable(name: "q", scope: !82, file: !8, line: 131, type: !90)
!117 = !DILocation(line: 131, column: 18, scope: !82)
!118 = !DILocalVariable(name: "p", scope: !82, file: !8, line: 132, type: !85)
!119 = !DILocation(line: 132, column: 15, scope: !82)
!120 = !DILocalVariable(name: "buflen", scope: !82, file: !8, line: 133, type: !110)
!121 = !DILocation(line: 133, column: 10, scope: !82)
!122 = !DILocalVariable(name: "buf", scope: !82, file: !8, line: 134, type: !90)
!123 = !DILocation(line: 134, column: 18, scope: !82)
!124 = !DILocation(line: 137, column: 4, scope: !82)
!125 = !DILocation(line: 137, column: 12, scope: !82)
!126 = !DILocation(line: 138, column: 4, scope: !82)
!127 = !DILocation(line: 138, column: 9, scope: !82)
!128 = !DILocation(line: 144, column: 12, scope: !129)
!129 = distinct !DILexicalBlock(scope: !82, file: !8, line: 144, column: 3)
!130 = !DILocation(line: 144, column: 8, scope: !129)
!131 = !DILocation(line: 144, column: 17, scope: !132)
!132 = distinct !DILexicalBlock(scope: !129, file: !8, line: 144, column: 3)
!133 = !DILocation(line: 144, column: 22, scope: !132)
!134 = !DILocation(line: 144, column: 3, scope: !129)
!135 = !DILocation(line: 144, column: 31, scope: !132)
!136 = !DILocation(line: 144, column: 3, scope: !132)
!137 = distinct !{!137, !134, !138, !139}
!138 = !DILocation(line: 145, column: 5, scope: !129)
!139 = !{!"llvm.loop.mustprogress"}
!140 = !DILocation(line: 146, column: 9, scope: !82)
!141 = !DILocation(line: 146, column: 13, scope: !82)
!142 = !DILocation(line: 146, column: 17, scope: !82)
!143 = !DILocation(line: 146, column: 28, scope: !82)
!144 = !DILocation(line: 147, column: 6, scope: !82)
!145 = !DILocation(line: 147, column: 5, scope: !82)
!146 = !DILocation(line: 146, column: 39, scope: !82)
!147 = !DILocation(line: 146, column: 7, scope: !82)
!148 = !DILocation(line: 148, column: 21, scope: !82)
!149 = !DILocation(line: 148, column: 9, scope: !82)
!150 = !DILocation(line: 148, column: 7, scope: !82)
!151 = !DILocation(line: 149, column: 8, scope: !152)
!152 = distinct !DILexicalBlock(scope: !82, file: !8, line: 149, column: 7)
!153 = !DILocation(line: 149, column: 7, scope: !152)
!154 = !DILocation(line: 150, column: 5, scope: !152)
!155 = !DILocation(line: 153, column: 7, scope: !82)
!156 = !DILocation(line: 153, column: 5, scope: !82)
!157 = !DILocalVariable(name: "w6", scope: !158, file: !8, line: 154, type: !110)
!158 = distinct !DILexicalBlock(scope: !82, file: !8, line: 154, column: 3)
!159 = !DILocation(line: 154, column: 15, scope: !158)
!160 = !DILocation(line: 154, column: 8, scope: !158)
!161 = !DILocation(line: 154, column: 23, scope: !162)
!162 = distinct !DILexicalBlock(scope: !158, file: !8, line: 154, column: 3)
!163 = !DILocation(line: 154, column: 26, scope: !162)
!164 = !DILocation(line: 154, column: 3, scope: !158)
!165 = !DILocation(line: 155, column: 5, scope: !162)
!166 = !DILocation(line: 155, column: 7, scope: !162)
!167 = !DILocation(line: 155, column: 11, scope: !162)
!168 = !DILocation(line: 154, column: 40, scope: !162)
!169 = !DILocation(line: 154, column: 3, scope: !162)
!170 = distinct !{!170, !164, !171, !139}
!171 = !DILocation(line: 155, column: 13, scope: !158)
!172 = !DILocation(line: 156, column: 3, scope: !82)
!173 = !DILocation(line: 157, column: 3, scope: !82)
!174 = !DILocation(line: 158, column: 7, scope: !175)
!175 = distinct !DILexicalBlock(scope: !82, file: !8, line: 158, column: 7)
!176 = !DILocation(line: 159, column: 5, scope: !177)
!177 = distinct !DILexicalBlock(scope: !175, file: !8, line: 158, column: 11)
!178 = !DILocation(line: 160, column: 3, scope: !177)
!179 = !DILocation(line: 162, column: 5, scope: !180)
!180 = distinct !DILexicalBlock(scope: !175, file: !8, line: 161, column: 8)
!181 = !DILocation(line: 164, column: 3, scope: !82)
!182 = !DILocation(line: 166, column: 7, scope: !183)
!183 = distinct !DILexicalBlock(scope: !82, file: !8, line: 166, column: 7)
!184 = !DILocation(line: 167, column: 7, scope: !185)
!185 = distinct !DILexicalBlock(scope: !183, file: !8, line: 166, column: 21)
!186 = !DILocation(line: 168, column: 3, scope: !185)
!187 = !DILocation(line: 171, column: 7, scope: !188)
!188 = distinct !DILexicalBlock(scope: !82, file: !8, line: 171, column: 7)
!189 = !DILocation(line: 171, column: 15, scope: !188)
!190 = !DILocation(line: 171, column: 22, scope: !188)
!191 = !DILocation(line: 171, column: 25, scope: !188)
!192 = !DILocation(line: 171, column: 33, scope: !188)
!193 = !DILocation(line: 172, column: 9, scope: !188)
!194 = !DILocation(line: 172, column: 5, scope: !188)
!195 = !DILocation(line: 175, column: 5, scope: !82)
!196 = !DILocation(line: 176, column: 3, scope: !82)
!197 = !DILocation(line: 176, column: 11, scope: !82)
!198 = !DILocation(line: 176, column: 10, scope: !82)
!199 = !DILocation(line: 178, column: 12, scope: !200)
!200 = distinct !DILexicalBlock(scope: !201, file: !8, line: 178, column: 11)
!201 = distinct !DILexicalBlock(scope: !82, file: !8, line: 177, column: 5)
!202 = !DILocation(line: 178, column: 11, scope: !200)
!203 = !DILocation(line: 178, column: 17, scope: !200)
!204 = !DILocation(line: 179, column: 15, scope: !205)
!205 = distinct !DILexicalBlock(scope: !200, file: !8, line: 178, column: 25)
!206 = !DILocation(line: 179, column: 9, scope: !205)
!207 = !DILocation(line: 180, column: 9, scope: !205)
!208 = !DILocation(line: 184, column: 11, scope: !201)
!209 = !DILocation(line: 185, column: 16, scope: !210)
!210 = distinct !DILexicalBlock(scope: !201, file: !8, line: 185, column: 7)
!211 = !DILocation(line: 185, column: 14, scope: !210)
!212 = !DILocation(line: 185, column: 12, scope: !210)
!213 = !DILocation(line: 185, column: 23, scope: !214)
!214 = distinct !DILexicalBlock(scope: !210, file: !8, line: 185, column: 7)
!215 = !DILocation(line: 185, column: 22, scope: !214)
!216 = !DILocation(line: 185, column: 25, scope: !214)
!217 = !DILocation(line: 185, column: 29, scope: !214)
!218 = !DILocation(line: 185, column: 28, scope: !214)
!219 = !DILocation(line: 185, column: 31, scope: !214)
!220 = !DILocation(line: 0, scope: !214)
!221 = !DILocation(line: 185, column: 7, scope: !210)
!222 = !DILocation(line: 187, column: 16, scope: !223)
!223 = distinct !DILexicalBlock(scope: !224, file: !8, line: 187, column: 15)
!224 = distinct !DILexicalBlock(scope: !214, file: !8, line: 186, column: 9)
!225 = !DILocation(line: 187, column: 15, scope: !223)
!226 = !DILocation(line: 187, column: 18, scope: !223)
!227 = !DILocation(line: 187, column: 26, scope: !223)
!228 = !DILocation(line: 187, column: 31, scope: !223)
!229 = !DILocation(line: 187, column: 33, scope: !223)
!230 = !DILocation(line: 187, column: 29, scope: !223)
!231 = !DILocation(line: 187, column: 38, scope: !223)
!232 = !DILocation(line: 188, column: 14, scope: !223)
!233 = !DILocation(line: 188, column: 13, scope: !223)
!234 = !DILocation(line: 189, column: 14, scope: !224)
!235 = !DILocation(line: 190, column: 9, scope: !224)
!236 = !DILocation(line: 185, column: 40, scope: !214)
!237 = !DILocation(line: 185, column: 7, scope: !214)
!238 = distinct !{!238, !221, !239, !139}
!239 = !DILocation(line: 190, column: 9, scope: !210)
!240 = !DILocation(line: 191, column: 11, scope: !241)
!241 = distinct !DILexicalBlock(scope: !201, file: !8, line: 191, column: 11)
!242 = !DILocation(line: 191, column: 15, scope: !241)
!243 = !DILocation(line: 192, column: 15, scope: !244)
!244 = distinct !DILexicalBlock(scope: !241, file: !8, line: 191, column: 27)
!245 = !DILocation(line: 192, column: 9, scope: !244)
!246 = !DILocation(line: 193, column: 9, scope: !244)
!247 = !DILocation(line: 197, column: 29, scope: !201)
!248 = !DILocation(line: 197, column: 14, scope: !201)
!249 = !DILocation(line: 197, column: 9, scope: !201)
!250 = !DILocation(line: 197, column: 12, scope: !201)
!251 = !DILocation(line: 198, column: 16, scope: !252)
!252 = distinct !DILexicalBlock(scope: !201, file: !8, line: 198, column: 7)
!253 = !DILocation(line: 198, column: 14, scope: !252)
!254 = !DILocation(line: 198, column: 12, scope: !252)
!255 = !DILocation(line: 198, column: 23, scope: !256)
!256 = distinct !DILexicalBlock(scope: !252, file: !8, line: 198, column: 7)
!257 = !DILocation(line: 198, column: 22, scope: !256)
!258 = !DILocation(line: 198, column: 25, scope: !256)
!259 = !DILocation(line: 198, column: 29, scope: !256)
!260 = !DILocation(line: 198, column: 28, scope: !256)
!261 = !DILocation(line: 198, column: 31, scope: !256)
!262 = !DILocation(line: 0, scope: !256)
!263 = !DILocation(line: 198, column: 7, scope: !252)
!264 = !DILocation(line: 200, column: 16, scope: !265)
!265 = distinct !DILexicalBlock(scope: !266, file: !8, line: 200, column: 15)
!266 = distinct !DILexicalBlock(scope: !256, file: !8, line: 199, column: 9)
!267 = !DILocation(line: 200, column: 15, scope: !265)
!268 = !DILocation(line: 200, column: 18, scope: !265)
!269 = !DILocation(line: 200, column: 26, scope: !265)
!270 = !DILocation(line: 200, column: 31, scope: !265)
!271 = !DILocation(line: 200, column: 33, scope: !265)
!272 = !DILocation(line: 200, column: 29, scope: !265)
!273 = !DILocation(line: 200, column: 38, scope: !265)
!274 = !DILocation(line: 201, column: 14, scope: !265)
!275 = !DILocation(line: 201, column: 13, scope: !265)
!276 = !DILocation(line: 202, column: 19, scope: !266)
!277 = !DILocation(line: 202, column: 18, scope: !266)
!278 = !DILocation(line: 202, column: 13, scope: !266)
!279 = !DILocation(line: 202, column: 16, scope: !266)
!280 = !DILocation(line: 203, column: 9, scope: !266)
!281 = !DILocation(line: 198, column: 40, scope: !256)
!282 = !DILocation(line: 198, column: 7, scope: !256)
!283 = distinct !{!283, !263, !284, !139}
!284 = !DILocation(line: 203, column: 9, scope: !252)
!285 = !DILocation(line: 206, column: 13, scope: !286)
!286 = distinct !DILexicalBlock(scope: !201, file: !8, line: 206, column: 11)
!287 = !DILocation(line: 206, column: 12, scope: !286)
!288 = !DILocation(line: 206, column: 11, scope: !286)
!289 = !DILocation(line: 207, column: 9, scope: !286)
!290 = !DILocation(line: 208, column: 14, scope: !201)
!291 = !DILocation(line: 208, column: 16, scope: !201)
!292 = !DILocation(line: 208, column: 12, scope: !201)
!293 = distinct !{!293, !196, !294, !139}
!294 = !DILocation(line: 209, column: 5, scope: !82)
!295 = !DILocation(line: 212, column: 5, scope: !82)
!296 = !DILocation(line: 212, column: 8, scope: !82)
!297 = !DILocation(line: 215, column: 3, scope: !82)
!298 = !DILocation(line: 216, column: 3, scope: !82)
!299 = !DILocation(line: 218, column: 5, scope: !82)
!300 = !DILocation(line: 219, column: 7, scope: !301)
!301 = distinct !DILexicalBlock(scope: !82, file: !8, line: 219, column: 7)
!302 = !DILocalVariable(name: "w6", scope: !303, file: !8, line: 221, type: !110)
!303 = distinct !DILexicalBlock(scope: !304, file: !8, line: 221, column: 7)
!304 = distinct !DILexicalBlock(scope: !301, file: !8, line: 220, column: 3)
!305 = !DILocation(line: 221, column: 19, scope: !303)
!306 = !DILocation(line: 221, column: 12, scope: !303)
!307 = !DILocation(line: 221, column: 27, scope: !308)
!308 = distinct !DILexicalBlock(scope: !303, file: !8, line: 221, column: 7)
!309 = !DILocation(line: 221, column: 30, scope: !308)
!310 = !DILocation(line: 221, column: 7, scope: !303)
!311 = !DILocation(line: 222, column: 9, scope: !308)
!312 = !DILocation(line: 222, column: 11, scope: !308)
!313 = !DILocation(line: 222, column: 15, scope: !308)
!314 = !DILocation(line: 221, column: 47, scope: !308)
!315 = !DILocation(line: 221, column: 7, scope: !308)
!316 = distinct !{!316, !310, !317, !139}
!317 = !DILocation(line: 222, column: 17, scope: !303)
!318 = !DILocation(line: 223, column: 8, scope: !304)
!319 = !DILocation(line: 224, column: 7, scope: !304)
!320 = !DILocation(line: 225, column: 7, scope: !304)
!321 = !DILocation(line: 226, column: 9, scope: !304)
!322 = !DILocation(line: 227, column: 3, scope: !304)
!323 = !DILocation(line: 228, column: 13, scope: !82)
!324 = !DILocation(line: 228, column: 17, scope: !82)
!325 = !DILocation(line: 228, column: 15, scope: !82)
!326 = !DILocation(line: 228, column: 10, scope: !82)
!327 = !DILocation(line: 234, column: 7, scope: !328)
!328 = distinct !DILexicalBlock(scope: !82, file: !8, line: 234, column: 7)
!329 = !DILocation(line: 235, column: 18, scope: !328)
!330 = !DILocation(line: 234, column: 49, scope: !328)
!331 = !DILocation(line: 234, column: 16, scope: !328)
!332 = !DILocation(line: 234, column: 14, scope: !328)
!333 = !DILocation(line: 236, column: 11, scope: !334)
!334 = distinct !DILexicalBlock(scope: !328, file: !8, line: 235, column: 52)
!335 = !DILocation(line: 236, column: 5, scope: !334)
!336 = !DILocation(line: 237, column: 5, scope: !334)
!337 = !DILocation(line: 241, column: 20, scope: !82)
!338 = !DILocation(line: 241, column: 14, scope: !82)
!339 = !DILocation(line: 241, column: 4, scope: !82)
!340 = !DILocation(line: 241, column: 12, scope: !82)
!341 = !DILocation(line: 242, column: 11, scope: !82)
!342 = !DILocation(line: 242, column: 4, scope: !82)
!343 = !DILocation(line: 242, column: 9, scope: !82)
!344 = !DILocation(line: 244, column: 3, scope: !82)
!345 = !DILocation(line: 245, column: 1, scope: !82)
