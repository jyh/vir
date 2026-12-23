; ModuleID = 'cares_create_query_whole.c'
source_filename = "cares_create_query_whole.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

@.str = private unnamed_addr constant [2 x i8] c".\00", align 1, !dbg !0

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @ares_create_query(ptr noundef %name, i32 noundef %dnsclass, i32 noundef %type, i16 noundef zeroext %id, i32 noundef %rd, ptr noundef %bufp, ptr noundef %buflenp, i32 noundef %max_udp_size) #0 !dbg !89 {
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
  store ptr %name, ptr %name.addr, align 8
    #dbg_declare(ptr %name.addr, !99, !DIExpression(), !100)
  store i32 %dnsclass, ptr %dnsclass.addr, align 4
    #dbg_declare(ptr %dnsclass.addr, !101, !DIExpression(), !102)
  store i32 %type, ptr %type.addr, align 4
    #dbg_declare(ptr %type.addr, !103, !DIExpression(), !104)
  store i16 %id, ptr %id.addr, align 2
    #dbg_declare(ptr %id.addr, !105, !DIExpression(), !106)
  store i32 %rd, ptr %rd.addr, align 4
    #dbg_declare(ptr %rd.addr, !107, !DIExpression(), !108)
  store ptr %bufp, ptr %bufp.addr, align 8
    #dbg_declare(ptr %bufp.addr, !109, !DIExpression(), !110)
  store ptr %buflenp, ptr %buflenp.addr, align 8
    #dbg_declare(ptr %buflenp.addr, !111, !DIExpression(), !112)
  store i32 %max_udp_size, ptr %max_udp_size.addr, align 4
    #dbg_declare(ptr %max_udp_size.addr, !113, !DIExpression(), !114)
    #dbg_declare(ptr %len, !115, !DIExpression(), !121)
    #dbg_declare(ptr %q, !122, !DIExpression(), !123)
    #dbg_declare(ptr %p, !124, !DIExpression(), !125)
    #dbg_declare(ptr %buflen, !126, !DIExpression(), !127)
    #dbg_declare(ptr %buf, !128, !DIExpression(), !129)
  %0 = load ptr, ptr %buflenp.addr, align 8, !dbg !130
  store i32 0, ptr %0, align 4, !dbg !131
  %1 = load ptr, ptr %bufp.addr, align 8, !dbg !132
  store ptr null, ptr %1, align 8, !dbg !133
  %2 = load ptr, ptr %name.addr, align 8, !dbg !134
  %call = call i64 @strlen(ptr noundef %2) #5, !dbg !135
  %add = add i64 %call, 2, !dbg !136
  %add1 = add i64 %add, 12, !dbg !137
  %add2 = add i64 %add1, 4, !dbg !138
  %3 = load i32, ptr %max_udp_size.addr, align 4, !dbg !139
  %tobool = icmp ne i32 %3, 0, !dbg !139
  %4 = zext i1 %tobool to i64, !dbg !139
  %cond = select i1 %tobool, i32 11, i32 0, !dbg !139
  %conv = sext i32 %cond to i64, !dbg !140
  %add3 = add i64 %add2, %conv, !dbg !141
  store i64 %add3, ptr %len, align 8, !dbg !142
  %5 = load i64, ptr %len, align 8, !dbg !143
  %call4 = call ptr @malloc(i64 noundef %5) #6, !dbg !144
  store ptr %call4, ptr %buf, align 8, !dbg !145
  %6 = load ptr, ptr %buf, align 8, !dbg !146
  %tobool5 = icmp ne ptr %6, null, !dbg !146
  br i1 %tobool5, label %if.end, label %if.then, !dbg !148

if.then:                                          ; preds = %entry
  store i32 15, ptr %retval, align 4, !dbg !149
  br label %return, !dbg !149

if.end:                                           ; preds = %entry
  %7 = load ptr, ptr %buf, align 8, !dbg !150
  store ptr %7, ptr %q, align 8, !dbg !151
  %8 = load ptr, ptr %q, align 8, !dbg !152
  %9 = load ptr, ptr %q, align 8, !dbg !152
  %10 = call i64 @llvm.objectsize.i64.p0(ptr %9, i1 false, i1 true, i1 false), !dbg !152
  %call6 = call ptr @__memset_chk(ptr noundef %8, i32 noundef 0, i64 noundef 12, i64 noundef %10) #5, !dbg !152
  %11 = load i16, ptr %id.addr, align 2, !dbg !153
  %conv7 = zext i16 %11 to i32, !dbg !153
  %shr = ashr i32 %conv7, 8, !dbg !153
  %and = and i32 %shr, 255, !dbg !153
  %conv8 = trunc i32 %and to i8, !dbg !153
  %12 = load ptr, ptr %q, align 8, !dbg !153
  %arrayidx = getelementptr inbounds i8, ptr %12, i64 0, !dbg !153
  store i8 %conv8, ptr %arrayidx, align 1, !dbg !153
  %13 = load i16, ptr %id.addr, align 2, !dbg !153
  %conv9 = zext i16 %13 to i32, !dbg !153
  %and10 = and i32 %conv9, 255, !dbg !153
  %conv11 = trunc i32 %and10 to i8, !dbg !153
  %14 = load ptr, ptr %q, align 8, !dbg !153
  %arrayidx12 = getelementptr inbounds i8, ptr %14, i64 1, !dbg !153
  store i8 %conv11, ptr %arrayidx12, align 1, !dbg !153
  %15 = load ptr, ptr %q, align 8, !dbg !154
  %arrayidx13 = getelementptr inbounds i8, ptr %15, i64 2, !dbg !154
  %16 = load i8, ptr %arrayidx13, align 1, !dbg !154
  %conv14 = zext i8 %16 to i32, !dbg !154
  %or = or i32 %conv14, 0, !dbg !154
  %conv15 = trunc i32 %or to i8, !dbg !154
  store i8 %conv15, ptr %arrayidx13, align 1, !dbg !154
  %17 = load i32, ptr %rd.addr, align 4, !dbg !155
  %tobool16 = icmp ne i32 %17, 0, !dbg !155
  br i1 %tobool16, label %if.then17, label %if.else, !dbg !155

if.then17:                                        ; preds = %if.end
  %18 = load ptr, ptr %q, align 8, !dbg !157
  %arrayidx18 = getelementptr inbounds i8, ptr %18, i64 2, !dbg !157
  %19 = load i8, ptr %arrayidx18, align 1, !dbg !157
  %conv19 = zext i8 %19 to i32, !dbg !157
  %or20 = or i32 %conv19, 1, !dbg !157
  %conv21 = trunc i32 %or20 to i8, !dbg !157
  store i8 %conv21, ptr %arrayidx18, align 1, !dbg !157
  br label %if.end26, !dbg !159

if.else:                                          ; preds = %if.end
  %20 = load ptr, ptr %q, align 8, !dbg !160
  %arrayidx22 = getelementptr inbounds i8, ptr %20, i64 2, !dbg !160
  %21 = load i8, ptr %arrayidx22, align 1, !dbg !160
  %conv23 = zext i8 %21 to i32, !dbg !160
  %or24 = or i32 %conv23, 0, !dbg !160
  %conv25 = trunc i32 %or24 to i8, !dbg !160
  store i8 %conv25, ptr %arrayidx22, align 1, !dbg !160
  br label %if.end26

if.end26:                                         ; preds = %if.else, %if.then17
  %22 = load ptr, ptr %q, align 8, !dbg !162
  %add.ptr = getelementptr inbounds i8, ptr %22, i64 4, !dbg !162
  %arrayidx27 = getelementptr inbounds i8, ptr %add.ptr, i64 0, !dbg !162
  store i8 0, ptr %arrayidx27, align 1, !dbg !162
  %23 = load ptr, ptr %q, align 8, !dbg !162
  %add.ptr28 = getelementptr inbounds i8, ptr %23, i64 4, !dbg !162
  %arrayidx29 = getelementptr inbounds i8, ptr %add.ptr28, i64 1, !dbg !162
  store i8 1, ptr %arrayidx29, align 1, !dbg !162
  %24 = load i32, ptr %max_udp_size.addr, align 4, !dbg !163
  %tobool30 = icmp ne i32 %24, 0, !dbg !163
  br i1 %tobool30, label %if.then31, label %if.end36, !dbg !163

if.then31:                                        ; preds = %if.end26
  %25 = load ptr, ptr %q, align 8, !dbg !165
  %add.ptr32 = getelementptr inbounds i8, ptr %25, i64 10, !dbg !165
  %arrayidx33 = getelementptr inbounds i8, ptr %add.ptr32, i64 0, !dbg !165
  store i8 0, ptr %arrayidx33, align 1, !dbg !165
  %26 = load ptr, ptr %q, align 8, !dbg !165
  %add.ptr34 = getelementptr inbounds i8, ptr %26, i64 10, !dbg !165
  %arrayidx35 = getelementptr inbounds i8, ptr %add.ptr34, i64 1, !dbg !165
  store i8 1, ptr %arrayidx35, align 1, !dbg !165
  br label %if.end36, !dbg !167

if.end36:                                         ; preds = %if.then31, %if.end26
  %27 = load ptr, ptr %name.addr, align 8, !dbg !168
  %call37 = call i32 @strcmp(ptr noundef %27, ptr noundef @.str) #5, !dbg !170
  %cmp = icmp eq i32 %call37, 0, !dbg !171
  br i1 %cmp, label %if.then39, label %if.end40, !dbg !171

if.then39:                                        ; preds = %if.end36
  %28 = load ptr, ptr %name.addr, align 8, !dbg !172
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %28, i32 1, !dbg !172
  store ptr %incdec.ptr, ptr %name.addr, align 8, !dbg !172
  br label %if.end40, !dbg !173

if.end40:                                         ; preds = %if.then39, %if.end36
  %29 = load ptr, ptr %q, align 8, !dbg !174
  %add.ptr41 = getelementptr inbounds i8, ptr %29, i64 12, !dbg !174
  store ptr %add.ptr41, ptr %q, align 8, !dbg !174
  br label %while.cond, !dbg !175

while.cond:                                       ; preds = %if.end96, %if.end40
  %30 = load ptr, ptr %name.addr, align 8, !dbg !176
  %31 = load i8, ptr %30, align 1, !dbg !177
  %tobool42 = icmp ne i8 %31, 0, !dbg !175
  br i1 %tobool42, label %while.body, label %while.end.loopexit, !dbg !175

while.body:                                       ; preds = %while.cond
  %32 = load ptr, ptr %name.addr, align 8, !dbg !178
  %33 = load i8, ptr %32, align 1, !dbg !181
  %conv43 = sext i8 %33 to i32, !dbg !181
  %cmp44 = icmp eq i32 %conv43, 46, !dbg !182
  br i1 %cmp44, label %if.then46, label %if.end47, !dbg !182

if.then46:                                        ; preds = %while.body
  %34 = load ptr, ptr %buf, align 8, !dbg !183
  call void @free(ptr noundef %34), !dbg !185
  store i32 8, ptr %retval, align 4, !dbg !186
  br label %return, !dbg !186

if.end47:                                         ; preds = %while.body
  store i64 0, ptr %len, align 8, !dbg !187
  %35 = load ptr, ptr %name.addr, align 8, !dbg !188
  store ptr %35, ptr %p, align 8, !dbg !190
  br label %for.cond, !dbg !191

for.cond:                                         ; preds = %for.inc, %if.end47
  %36 = load ptr, ptr %p, align 8, !dbg !192
  %37 = load i8, ptr %36, align 1, !dbg !194
  %conv48 = sext i8 %37 to i32, !dbg !194
  %tobool49 = icmp ne i32 %conv48, 0, !dbg !194
  br i1 %tobool49, label %land.rhs, label %land.end, !dbg !195

land.rhs:                                         ; preds = %for.cond
  %38 = load ptr, ptr %p, align 8, !dbg !196
  %39 = load i8, ptr %38, align 1, !dbg !197
  %conv50 = sext i8 %39 to i32, !dbg !197
  %cmp51 = icmp ne i32 %conv50, 46, !dbg !198
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond
  %40 = phi i1 [ false, %for.cond ], [ %cmp51, %land.rhs ], !dbg !199
  br i1 %40, label %for.body, label %for.end, !dbg !200

for.body:                                         ; preds = %land.end
  %41 = load ptr, ptr %p, align 8, !dbg !201
  %42 = load i8, ptr %41, align 1, !dbg !204
  %conv53 = sext i8 %42 to i32, !dbg !204
  %cmp54 = icmp eq i32 %conv53, 92, !dbg !205
  br i1 %cmp54, label %land.lhs.true, label %if.end62, !dbg !206

land.lhs.true:                                    ; preds = %for.body
  %43 = load ptr, ptr %p, align 8, !dbg !207
  %add.ptr56 = getelementptr inbounds i8, ptr %43, i64 1, !dbg !208
  %44 = load i8, ptr %add.ptr56, align 1, !dbg !209
  %conv57 = sext i8 %44 to i32, !dbg !209
  %cmp58 = icmp ne i32 %conv57, 0, !dbg !210
  br i1 %cmp58, label %if.then60, label %if.end62, !dbg !206

if.then60:                                        ; preds = %land.lhs.true
  %45 = load ptr, ptr %p, align 8, !dbg !211
  %incdec.ptr61 = getelementptr inbounds nuw i8, ptr %45, i32 1, !dbg !211
  store ptr %incdec.ptr61, ptr %p, align 8, !dbg !211
  br label %if.end62, !dbg !212

if.end62:                                         ; preds = %if.then60, %land.lhs.true, %for.body
  %46 = load i64, ptr %len, align 8, !dbg !213
  %inc = add i64 %46, 1, !dbg !213
  store i64 %inc, ptr %len, align 8, !dbg !213
  br label %for.inc, !dbg !214

for.inc:                                          ; preds = %if.end62
  %47 = load ptr, ptr %p, align 8, !dbg !215
  %incdec.ptr63 = getelementptr inbounds nuw i8, ptr %47, i32 1, !dbg !215
  store ptr %incdec.ptr63, ptr %p, align 8, !dbg !215
  br label %for.cond, !dbg !216, !llvm.loop !217

for.end:                                          ; preds = %land.end
  %48 = load i64, ptr %len, align 8, !dbg !220
  %cmp64 = icmp ugt i64 %48, 63, !dbg !222
  br i1 %cmp64, label %if.then66, label %if.end67, !dbg !222

if.then66:                                        ; preds = %for.end
  %49 = load ptr, ptr %buf, align 8, !dbg !223
  call void @free(ptr noundef %49), !dbg !225
  store i32 8, ptr %retval, align 4, !dbg !226
  br label %return, !dbg !226

if.end67:                                         ; preds = %for.end
  %50 = load i64, ptr %len, align 8, !dbg !227
  %conv68 = trunc i64 %50 to i8, !dbg !228
  %51 = load ptr, ptr %q, align 8, !dbg !229
  %incdec.ptr69 = getelementptr inbounds nuw i8, ptr %51, i32 1, !dbg !229
  store ptr %incdec.ptr69, ptr %q, align 8, !dbg !229
  store i8 %conv68, ptr %51, align 1, !dbg !230
  %52 = load ptr, ptr %name.addr, align 8, !dbg !231
  store ptr %52, ptr %p, align 8, !dbg !233
  br label %for.cond70, !dbg !234

for.cond70:                                       ; preds = %for.inc91, %if.end67
  %53 = load ptr, ptr %p, align 8, !dbg !235
  %54 = load i8, ptr %53, align 1, !dbg !237
  %conv71 = sext i8 %54 to i32, !dbg !237
  %tobool72 = icmp ne i32 %conv71, 0, !dbg !237
  br i1 %tobool72, label %land.rhs73, label %land.end77, !dbg !238

land.rhs73:                                       ; preds = %for.cond70
  %55 = load ptr, ptr %p, align 8, !dbg !239
  %56 = load i8, ptr %55, align 1, !dbg !240
  %conv74 = sext i8 %56 to i32, !dbg !240
  %cmp75 = icmp ne i32 %conv74, 46, !dbg !241
  br label %land.end77

land.end77:                                       ; preds = %land.rhs73, %for.cond70
  %57 = phi i1 [ false, %for.cond70 ], [ %cmp75, %land.rhs73 ], !dbg !242
  br i1 %57, label %for.body78, label %for.end93, !dbg !243

for.body78:                                       ; preds = %land.end77
  %58 = load ptr, ptr %p, align 8, !dbg !244
  %59 = load i8, ptr %58, align 1, !dbg !247
  %conv79 = sext i8 %59 to i32, !dbg !247
  %cmp80 = icmp eq i32 %conv79, 92, !dbg !248
  br i1 %cmp80, label %land.lhs.true82, label %if.end89, !dbg !249

land.lhs.true82:                                  ; preds = %for.body78
  %60 = load ptr, ptr %p, align 8, !dbg !250
  %add.ptr83 = getelementptr inbounds i8, ptr %60, i64 1, !dbg !251
  %61 = load i8, ptr %add.ptr83, align 1, !dbg !252
  %conv84 = sext i8 %61 to i32, !dbg !252
  %cmp85 = icmp ne i32 %conv84, 0, !dbg !253
  br i1 %cmp85, label %if.then87, label %if.end89, !dbg !249

if.then87:                                        ; preds = %land.lhs.true82
  %62 = load ptr, ptr %p, align 8, !dbg !254
  %incdec.ptr88 = getelementptr inbounds nuw i8, ptr %62, i32 1, !dbg !254
  store ptr %incdec.ptr88, ptr %p, align 8, !dbg !254
  br label %if.end89, !dbg !255

if.end89:                                         ; preds = %if.then87, %land.lhs.true82, %for.body78
  %63 = load ptr, ptr %p, align 8, !dbg !256
  %64 = load i8, ptr %63, align 1, !dbg !257
  %65 = load ptr, ptr %q, align 8, !dbg !258
  %incdec.ptr90 = getelementptr inbounds nuw i8, ptr %65, i32 1, !dbg !258
  store ptr %incdec.ptr90, ptr %q, align 8, !dbg !258
  store i8 %64, ptr %65, align 1, !dbg !259
  br label %for.inc91, !dbg !260

for.inc91:                                        ; preds = %if.end89
  %66 = load ptr, ptr %p, align 8, !dbg !261
  %incdec.ptr92 = getelementptr inbounds nuw i8, ptr %66, i32 1, !dbg !261
  store ptr %incdec.ptr92, ptr %p, align 8, !dbg !261
  br label %for.cond70, !dbg !262, !llvm.loop !263

for.end93:                                        ; preds = %land.end77
  %67 = load ptr, ptr %p, align 8, !dbg !265
  %68 = load i8, ptr %67, align 1, !dbg !267
  %tobool94 = icmp ne i8 %68, 0, !dbg !267
  br i1 %tobool94, label %if.end96, label %if.then95, !dbg !268

if.then95:                                        ; preds = %for.end93
  br label %while.end, !dbg !269

if.end96:                                         ; preds = %for.end93
  %69 = load ptr, ptr %p, align 8, !dbg !270
  %add.ptr97 = getelementptr inbounds i8, ptr %69, i64 1, !dbg !271
  store ptr %add.ptr97, ptr %name.addr, align 8, !dbg !272
  br label %while.cond, !dbg !175, !llvm.loop !273

while.end.loopexit:                               ; preds = %while.cond
  br label %while.end, !dbg !275

while.end:                                        ; preds = %while.end.loopexit, %if.then95
  %70 = load ptr, ptr %q, align 8, !dbg !275
  %incdec.ptr98 = getelementptr inbounds nuw i8, ptr %70, i32 1, !dbg !275
  store ptr %incdec.ptr98, ptr %q, align 8, !dbg !275
  store i8 0, ptr %70, align 1, !dbg !276
  %71 = load i32, ptr %type.addr, align 4, !dbg !277
  %shr99 = ashr i32 %71, 8, !dbg !277
  %and100 = and i32 %shr99, 255, !dbg !277
  %conv101 = trunc i32 %and100 to i8, !dbg !277
  %72 = load ptr, ptr %q, align 8, !dbg !277
  %arrayidx102 = getelementptr inbounds i8, ptr %72, i64 0, !dbg !277
  store i8 %conv101, ptr %arrayidx102, align 1, !dbg !277
  %73 = load i32, ptr %type.addr, align 4, !dbg !277
  %and103 = and i32 %73, 255, !dbg !277
  %conv104 = trunc i32 %and103 to i8, !dbg !277
  %74 = load ptr, ptr %q, align 8, !dbg !277
  %arrayidx105 = getelementptr inbounds i8, ptr %74, i64 1, !dbg !277
  store i8 %conv104, ptr %arrayidx105, align 1, !dbg !277
  %75 = load i32, ptr %dnsclass.addr, align 4, !dbg !278
  %shr106 = ashr i32 %75, 8, !dbg !278
  %and107 = and i32 %shr106, 255, !dbg !278
  %conv108 = trunc i32 %and107 to i8, !dbg !278
  %76 = load ptr, ptr %q, align 8, !dbg !278
  %add.ptr109 = getelementptr inbounds i8, ptr %76, i64 2, !dbg !278
  %arrayidx110 = getelementptr inbounds i8, ptr %add.ptr109, i64 0, !dbg !278
  store i8 %conv108, ptr %arrayidx110, align 1, !dbg !278
  %77 = load i32, ptr %dnsclass.addr, align 4, !dbg !278
  %and111 = and i32 %77, 255, !dbg !278
  %conv112 = trunc i32 %and111 to i8, !dbg !278
  %78 = load ptr, ptr %q, align 8, !dbg !278
  %add.ptr113 = getelementptr inbounds i8, ptr %78, i64 2, !dbg !278
  %arrayidx114 = getelementptr inbounds i8, ptr %add.ptr113, i64 1, !dbg !278
  store i8 %conv112, ptr %arrayidx114, align 1, !dbg !278
  %79 = load ptr, ptr %q, align 8, !dbg !279
  %add.ptr115 = getelementptr inbounds i8, ptr %79, i64 4, !dbg !279
  store ptr %add.ptr115, ptr %q, align 8, !dbg !279
  %80 = load i32, ptr %max_udp_size.addr, align 4, !dbg !280
  %tobool116 = icmp ne i32 %80, 0, !dbg !280
  br i1 %tobool116, label %if.then117, label %if.end132, !dbg !280

if.then117:                                       ; preds = %while.end
  %81 = load ptr, ptr %q, align 8, !dbg !282
  %82 = load ptr, ptr %q, align 8, !dbg !282
  %83 = call i64 @llvm.objectsize.i64.p0(ptr %82, i1 false, i1 true, i1 false), !dbg !282
  %call118 = call ptr @__memset_chk(ptr noundef %81, i32 noundef 0, i64 noundef 11, i64 noundef %83) #5, !dbg !282
  %84 = load ptr, ptr %q, align 8, !dbg !284
  %incdec.ptr119 = getelementptr inbounds nuw i8, ptr %84, i32 1, !dbg !284
  store ptr %incdec.ptr119, ptr %q, align 8, !dbg !284
  %85 = load ptr, ptr %q, align 8, !dbg !285
  %arrayidx120 = getelementptr inbounds i8, ptr %85, i64 0, !dbg !285
  store i8 0, ptr %arrayidx120, align 1, !dbg !285
  %86 = load ptr, ptr %q, align 8, !dbg !285
  %arrayidx121 = getelementptr inbounds i8, ptr %86, i64 1, !dbg !285
  store i8 41, ptr %arrayidx121, align 1, !dbg !285
  %87 = load i32, ptr %max_udp_size.addr, align 4, !dbg !286
  %shr122 = ashr i32 %87, 8, !dbg !286
  %and123 = and i32 %shr122, 255, !dbg !286
  %conv124 = trunc i32 %and123 to i8, !dbg !286
  %88 = load ptr, ptr %q, align 8, !dbg !286
  %add.ptr125 = getelementptr inbounds i8, ptr %88, i64 2, !dbg !286
  %arrayidx126 = getelementptr inbounds i8, ptr %add.ptr125, i64 0, !dbg !286
  store i8 %conv124, ptr %arrayidx126, align 1, !dbg !286
  %89 = load i32, ptr %max_udp_size.addr, align 4, !dbg !286
  %and127 = and i32 %89, 255, !dbg !286
  %conv128 = trunc i32 %and127 to i8, !dbg !286
  %90 = load ptr, ptr %q, align 8, !dbg !286
  %add.ptr129 = getelementptr inbounds i8, ptr %90, i64 2, !dbg !286
  %arrayidx130 = getelementptr inbounds i8, ptr %add.ptr129, i64 1, !dbg !286
  store i8 %conv128, ptr %arrayidx130, align 1, !dbg !286
  %91 = load ptr, ptr %q, align 8, !dbg !287
  %add.ptr131 = getelementptr inbounds i8, ptr %91, i64 10, !dbg !287
  store ptr %add.ptr131, ptr %q, align 8, !dbg !287
  br label %if.end132, !dbg !288

if.end132:                                        ; preds = %if.then117, %while.end
  %92 = load ptr, ptr %q, align 8, !dbg !289
  %93 = load ptr, ptr %buf, align 8, !dbg !290
  %sub.ptr.lhs.cast = ptrtoint ptr %92 to i64, !dbg !291
  %sub.ptr.rhs.cast = ptrtoint ptr %93 to i64, !dbg !291
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !291
  store i64 %sub.ptr.sub, ptr %buflen, align 8, !dbg !292
  %94 = load i64, ptr %buflen, align 8, !dbg !293
  %95 = load i32, ptr %max_udp_size.addr, align 4, !dbg !295
  %tobool133 = icmp ne i32 %95, 0, !dbg !295
  %96 = zext i1 %tobool133 to i64, !dbg !295
  %cond134 = select i1 %tobool133, i32 11, i32 0, !dbg !295
  %add135 = add nsw i32 271, %cond134, !dbg !296
  %conv136 = sext i32 %add135 to i64, !dbg !297
  %cmp137 = icmp ugt i64 %94, %conv136, !dbg !298
  br i1 %cmp137, label %if.then139, label %if.end140, !dbg !298

if.then139:                                       ; preds = %if.end132
  %97 = load ptr, ptr %buf, align 8, !dbg !299
  call void @free(ptr noundef %97), !dbg !301
  store i32 8, ptr %retval, align 4, !dbg !302
  br label %return, !dbg !302

if.end140:                                        ; preds = %if.end132
  %98 = load i64, ptr %buflen, align 8, !dbg !303
  %conv141 = trunc i64 %98 to i32, !dbg !304
  %99 = load ptr, ptr %buflenp.addr, align 8, !dbg !305
  store i32 %conv141, ptr %99, align 4, !dbg !306
  %100 = load ptr, ptr %buf, align 8, !dbg !307
  %101 = load ptr, ptr %bufp.addr, align 8, !dbg !308
  store ptr %100, ptr %101, align 8, !dbg !309
  store i32 0, ptr %retval, align 4, !dbg !310
  br label %return, !dbg !310

return:                                           ; preds = %if.end140, %if.then139, %if.then66, %if.then46, %if.then
  %102 = load i32, ptr %retval, align 4, !dbg !311
  ret i32 %102, !dbg !311
}

; Function Attrs: nounwind
declare i64 @strlen(ptr noundef) #1

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #2

; Function Attrs: nounwind
declare ptr @__memset_chk(ptr noundef, i32 noundef, i64 noundef, i64 noundef) #1

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.objectsize.i64.p0(ptr, i1 immarg, i1 immarg, i1 immarg) #3

; Function Attrs: nounwind
declare i32 @strcmp(ptr noundef, ptr noundef) #1

declare void @free(ptr noundef) #4

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { nounwind "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { allocsize(0) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #5 = { nounwind }
attributes #6 = { allocsize(0) }

!llvm.module.flags = !{!7, !8, !9, !10, !11, !12, !13}
!llvm.dbg.cu = !{!14}
!llvm.ident = !{!88}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 167, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "cares_create_query_whole.c", directory: ".", checksumkind: CSK_MD5, checksum: "73e22d1e34ddd19863c56f49d93a4b84")
!3 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 16, elements: !5)
!4 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!5 = !{!6}
!6 = !DISubrange(count: 2)
!7 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!8 = !{i32 7, !"Dwarf Version", i32 5}
!9 = !{i32 2, !"Debug Info Version", i32 3}
!10 = !{i32 1, !"wchar_size", i32 4}
!11 = !{i32 8, !"PIC Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 1}
!13 = !{i32 7, !"frame-pointer", i32 1}
!14 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, enums: !15, retainedTypes: !84, globals: !87, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!15 = !{!16, !25}
!16 = !DICompositeType(tag: DW_TAG_enumeration_type, name: "__ns_opcode", file: !2, line: 87, baseType: !17, size: 32, elements: !18)
!17 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!18 = !{!19, !20, !21, !22, !23, !24}
!19 = !DIEnumerator(name: "ns_o_query", value: 0)
!20 = !DIEnumerator(name: "ns_o_iquery", value: 1)
!21 = !DIEnumerator(name: "ns_o_status", value: 2)
!22 = !DIEnumerator(name: "ns_o_notify", value: 4)
!23 = !DIEnumerator(name: "ns_o_update", value: 5)
!24 = !DIEnumerator(name: "ns_o_max", value: 6)
!25 = !DICompositeType(tag: DW_TAG_enumeration_type, name: "__ns_type", file: !2, line: 28, baseType: !17, size: 32, elements: !26)
!26 = !{!27, !28, !29, !30, !31, !32, !33, !34, !35, !36, !37, !38, !39, !40, !41, !42, !43, !44, !45, !46, !47, !48, !49, !50, !51, !52, !53, !54, !55, !56, !57, !58, !59, !60, !61, !62, !63, !64, !65, !66, !67, !68, !69, !70, !71, !72, !73, !74, !75, !76, !77, !78, !79, !80, !81, !82, !83}
!27 = !DIEnumerator(name: "ns_t_invalid", value: 0)
!28 = !DIEnumerator(name: "ns_t_a", value: 1)
!29 = !DIEnumerator(name: "ns_t_ns", value: 2)
!30 = !DIEnumerator(name: "ns_t_md", value: 3)
!31 = !DIEnumerator(name: "ns_t_mf", value: 4)
!32 = !DIEnumerator(name: "ns_t_cname", value: 5)
!33 = !DIEnumerator(name: "ns_t_soa", value: 6)
!34 = !DIEnumerator(name: "ns_t_mb", value: 7)
!35 = !DIEnumerator(name: "ns_t_mg", value: 8)
!36 = !DIEnumerator(name: "ns_t_mr", value: 9)
!37 = !DIEnumerator(name: "ns_t_null", value: 10)
!38 = !DIEnumerator(name: "ns_t_wks", value: 11)
!39 = !DIEnumerator(name: "ns_t_ptr", value: 12)
!40 = !DIEnumerator(name: "ns_t_hinfo", value: 13)
!41 = !DIEnumerator(name: "ns_t_minfo", value: 14)
!42 = !DIEnumerator(name: "ns_t_mx", value: 15)
!43 = !DIEnumerator(name: "ns_t_txt", value: 16)
!44 = !DIEnumerator(name: "ns_t_rp", value: 17)
!45 = !DIEnumerator(name: "ns_t_afsdb", value: 18)
!46 = !DIEnumerator(name: "ns_t_x25", value: 19)
!47 = !DIEnumerator(name: "ns_t_isdn", value: 20)
!48 = !DIEnumerator(name: "ns_t_rt", value: 21)
!49 = !DIEnumerator(name: "ns_t_nsap", value: 22)
!50 = !DIEnumerator(name: "ns_t_nsap_ptr", value: 23)
!51 = !DIEnumerator(name: "ns_t_sig", value: 24)
!52 = !DIEnumerator(name: "ns_t_key", value: 25)
!53 = !DIEnumerator(name: "ns_t_px", value: 26)
!54 = !DIEnumerator(name: "ns_t_gpos", value: 27)
!55 = !DIEnumerator(name: "ns_t_aaaa", value: 28)
!56 = !DIEnumerator(name: "ns_t_loc", value: 29)
!57 = !DIEnumerator(name: "ns_t_nxt", value: 30)
!58 = !DIEnumerator(name: "ns_t_eid", value: 31)
!59 = !DIEnumerator(name: "ns_t_nimloc", value: 32)
!60 = !DIEnumerator(name: "ns_t_srv", value: 33)
!61 = !DIEnumerator(name: "ns_t_atma", value: 34)
!62 = !DIEnumerator(name: "ns_t_naptr", value: 35)
!63 = !DIEnumerator(name: "ns_t_kx", value: 36)
!64 = !DIEnumerator(name: "ns_t_cert", value: 37)
!65 = !DIEnumerator(name: "ns_t_a6", value: 38)
!66 = !DIEnumerator(name: "ns_t_dname", value: 39)
!67 = !DIEnumerator(name: "ns_t_sink", value: 40)
!68 = !DIEnumerator(name: "ns_t_opt", value: 41)
!69 = !DIEnumerator(name: "ns_t_apl", value: 42)
!70 = !DIEnumerator(name: "ns_t_ds", value: 43)
!71 = !DIEnumerator(name: "ns_t_sshfp", value: 44)
!72 = !DIEnumerator(name: "ns_t_rrsig", value: 46)
!73 = !DIEnumerator(name: "ns_t_nsec", value: 47)
!74 = !DIEnumerator(name: "ns_t_dnskey", value: 48)
!75 = !DIEnumerator(name: "ns_t_tkey", value: 249)
!76 = !DIEnumerator(name: "ns_t_tsig", value: 250)
!77 = !DIEnumerator(name: "ns_t_ixfr", value: 251)
!78 = !DIEnumerator(name: "ns_t_axfr", value: 252)
!79 = !DIEnumerator(name: "ns_t_mailb", value: 253)
!80 = !DIEnumerator(name: "ns_t_maila", value: 254)
!81 = !DIEnumerator(name: "ns_t_any", value: 255)
!82 = !DIEnumerator(name: "ns_t_zxfr", value: 256)
!83 = !DIEnumerator(name: "ns_t_max", value: 65536)
!84 = !{!85, !86}
!85 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!86 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!87 = !{!0}
!88 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!89 = distinct !DISubprogram(name: "ares_create_query", scope: !2, file: !2, line: 125, type: !90, scopeLine: 128, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !14, retainedNodes: !98)
!90 = !DISubroutineType(types: !91)
!91 = !{!86, !92, !86, !86, !94, !86, !95, !97, !86}
!92 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !93, size: 64)
!93 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !4)
!94 = !DIBasicType(name: "unsigned short", size: 16, encoding: DW_ATE_unsigned)
!95 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !96, size: 64)
!96 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !85, size: 64)
!97 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !86, size: 64)
!98 = !{}
!99 = !DILocalVariable(name: "name", arg: 1, scope: !89, file: !2, line: 125, type: !92)
!100 = !DILocation(line: 125, column: 35, scope: !89)
!101 = !DILocalVariable(name: "dnsclass", arg: 2, scope: !89, file: !2, line: 125, type: !86)
!102 = !DILocation(line: 125, column: 45, scope: !89)
!103 = !DILocalVariable(name: "type", arg: 3, scope: !89, file: !2, line: 125, type: !86)
!104 = !DILocation(line: 125, column: 59, scope: !89)
!105 = !DILocalVariable(name: "id", arg: 4, scope: !89, file: !2, line: 126, type: !94)
!106 = !DILocation(line: 126, column: 38, scope: !89)
!107 = !DILocalVariable(name: "rd", arg: 5, scope: !89, file: !2, line: 126, type: !86)
!108 = !DILocation(line: 126, column: 46, scope: !89)
!109 = !DILocalVariable(name: "bufp", arg: 6, scope: !89, file: !2, line: 126, type: !95)
!110 = !DILocation(line: 126, column: 66, scope: !89)
!111 = !DILocalVariable(name: "buflenp", arg: 7, scope: !89, file: !2, line: 127, type: !97)
!112 = !DILocation(line: 127, column: 28, scope: !89)
!113 = !DILocalVariable(name: "max_udp_size", arg: 8, scope: !89, file: !2, line: 127, type: !86)
!114 = !DILocation(line: 127, column: 41, scope: !89)
!115 = !DILocalVariable(name: "len", scope: !89, file: !2, line: 129, type: !116)
!116 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !117, line: 50, baseType: !118)
!117 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "f7981334d28e0c246f35cd24042aa2a4")
!118 = !DIDerivedType(tag: DW_TAG_typedef, name: "__darwin_size_t", file: !119, line: 87, baseType: !120)
!119 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/arm/_types.h", directory: "", checksumkind: CSK_MD5, checksum: "b270144f57ae258d0ce80b8f87be068c")
!120 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!121 = !DILocation(line: 129, column: 10, scope: !89)
!122 = !DILocalVariable(name: "q", scope: !89, file: !2, line: 130, type: !96)
!123 = !DILocation(line: 130, column: 18, scope: !89)
!124 = !DILocalVariable(name: "p", scope: !89, file: !2, line: 131, type: !92)
!125 = !DILocation(line: 131, column: 15, scope: !89)
!126 = !DILocalVariable(name: "buflen", scope: !89, file: !2, line: 132, type: !116)
!127 = !DILocation(line: 132, column: 10, scope: !89)
!128 = !DILocalVariable(name: "buf", scope: !89, file: !2, line: 133, type: !96)
!129 = !DILocation(line: 133, column: 18, scope: !89)
!130 = !DILocation(line: 136, column: 4, scope: !89)
!131 = !DILocation(line: 136, column: 12, scope: !89)
!132 = !DILocation(line: 137, column: 4, scope: !89)
!133 = !DILocation(line: 137, column: 9, scope: !89)
!134 = !DILocation(line: 143, column: 16, scope: !89)
!135 = !DILocation(line: 143, column: 9, scope: !89)
!136 = !DILocation(line: 143, column: 22, scope: !89)
!137 = !DILocation(line: 143, column: 26, scope: !89)
!138 = !DILocation(line: 143, column: 37, scope: !89)
!139 = !DILocation(line: 144, column: 6, scope: !89)
!140 = !DILocation(line: 144, column: 5, scope: !89)
!141 = !DILocation(line: 143, column: 48, scope: !89)
!142 = !DILocation(line: 143, column: 7, scope: !89)
!143 = !DILocation(line: 145, column: 21, scope: !89)
!144 = !DILocation(line: 145, column: 9, scope: !89)
!145 = !DILocation(line: 145, column: 7, scope: !89)
!146 = !DILocation(line: 146, column: 8, scope: !147)
!147 = distinct !DILexicalBlock(scope: !89, file: !2, line: 146, column: 7)
!148 = !DILocation(line: 146, column: 7, scope: !147)
!149 = !DILocation(line: 147, column: 5, scope: !147)
!150 = !DILocation(line: 150, column: 7, scope: !89)
!151 = !DILocation(line: 150, column: 5, scope: !89)
!152 = !DILocation(line: 151, column: 3, scope: !89)
!153 = !DILocation(line: 152, column: 3, scope: !89)
!154 = !DILocation(line: 153, column: 3, scope: !89)
!155 = !DILocation(line: 154, column: 7, scope: !156)
!156 = distinct !DILexicalBlock(scope: !89, file: !2, line: 154, column: 7)
!157 = !DILocation(line: 155, column: 5, scope: !158)
!158 = distinct !DILexicalBlock(scope: !156, file: !2, line: 154, column: 11)
!159 = !DILocation(line: 156, column: 3, scope: !158)
!160 = !DILocation(line: 158, column: 5, scope: !161)
!161 = distinct !DILexicalBlock(scope: !156, file: !2, line: 157, column: 8)
!162 = !DILocation(line: 160, column: 3, scope: !89)
!163 = !DILocation(line: 162, column: 7, scope: !164)
!164 = distinct !DILexicalBlock(scope: !89, file: !2, line: 162, column: 7)
!165 = !DILocation(line: 163, column: 7, scope: !166)
!166 = distinct !DILexicalBlock(scope: !164, file: !2, line: 162, column: 21)
!167 = !DILocation(line: 164, column: 3, scope: !166)
!168 = !DILocation(line: 167, column: 14, scope: !169)
!169 = distinct !DILexicalBlock(scope: !89, file: !2, line: 167, column: 7)
!170 = !DILocation(line: 167, column: 7, scope: !169)
!171 = !DILocation(line: 167, column: 25, scope: !169)
!172 = !DILocation(line: 168, column: 9, scope: !169)
!173 = !DILocation(line: 168, column: 5, scope: !169)
!174 = !DILocation(line: 171, column: 5, scope: !89)
!175 = !DILocation(line: 172, column: 3, scope: !89)
!176 = !DILocation(line: 172, column: 11, scope: !89)
!177 = !DILocation(line: 172, column: 10, scope: !89)
!178 = !DILocation(line: 174, column: 12, scope: !179)
!179 = distinct !DILexicalBlock(scope: !180, file: !2, line: 174, column: 11)
!180 = distinct !DILexicalBlock(scope: !89, file: !2, line: 173, column: 5)
!181 = !DILocation(line: 174, column: 11, scope: !179)
!182 = !DILocation(line: 174, column: 17, scope: !179)
!183 = !DILocation(line: 175, column: 15, scope: !184)
!184 = distinct !DILexicalBlock(scope: !179, file: !2, line: 174, column: 25)
!185 = !DILocation(line: 175, column: 9, scope: !184)
!186 = !DILocation(line: 176, column: 9, scope: !184)
!187 = !DILocation(line: 180, column: 11, scope: !180)
!188 = !DILocation(line: 181, column: 16, scope: !189)
!189 = distinct !DILexicalBlock(scope: !180, file: !2, line: 181, column: 7)
!190 = !DILocation(line: 181, column: 14, scope: !189)
!191 = !DILocation(line: 181, column: 12, scope: !189)
!192 = !DILocation(line: 181, column: 23, scope: !193)
!193 = distinct !DILexicalBlock(scope: !189, file: !2, line: 181, column: 7)
!194 = !DILocation(line: 181, column: 22, scope: !193)
!195 = !DILocation(line: 181, column: 25, scope: !193)
!196 = !DILocation(line: 181, column: 29, scope: !193)
!197 = !DILocation(line: 181, column: 28, scope: !193)
!198 = !DILocation(line: 181, column: 31, scope: !193)
!199 = !DILocation(line: 0, scope: !193)
!200 = !DILocation(line: 181, column: 7, scope: !189)
!201 = !DILocation(line: 183, column: 16, scope: !202)
!202 = distinct !DILexicalBlock(scope: !203, file: !2, line: 183, column: 15)
!203 = distinct !DILexicalBlock(scope: !193, file: !2, line: 182, column: 9)
!204 = !DILocation(line: 183, column: 15, scope: !202)
!205 = !DILocation(line: 183, column: 18, scope: !202)
!206 = !DILocation(line: 183, column: 26, scope: !202)
!207 = !DILocation(line: 183, column: 31, scope: !202)
!208 = !DILocation(line: 183, column: 33, scope: !202)
!209 = !DILocation(line: 183, column: 29, scope: !202)
!210 = !DILocation(line: 183, column: 38, scope: !202)
!211 = !DILocation(line: 184, column: 14, scope: !202)
!212 = !DILocation(line: 184, column: 13, scope: !202)
!213 = !DILocation(line: 185, column: 14, scope: !203)
!214 = !DILocation(line: 186, column: 9, scope: !203)
!215 = !DILocation(line: 181, column: 40, scope: !193)
!216 = !DILocation(line: 181, column: 7, scope: !193)
!217 = distinct !{!217, !200, !218, !219}
!218 = !DILocation(line: 186, column: 9, scope: !189)
!219 = !{!"llvm.loop.mustprogress"}
!220 = !DILocation(line: 187, column: 11, scope: !221)
!221 = distinct !DILexicalBlock(scope: !180, file: !2, line: 187, column: 11)
!222 = !DILocation(line: 187, column: 15, scope: !221)
!223 = !DILocation(line: 188, column: 15, scope: !224)
!224 = distinct !DILexicalBlock(scope: !221, file: !2, line: 187, column: 27)
!225 = !DILocation(line: 188, column: 9, scope: !224)
!226 = !DILocation(line: 189, column: 9, scope: !224)
!227 = !DILocation(line: 193, column: 29, scope: !180)
!228 = !DILocation(line: 193, column: 14, scope: !180)
!229 = !DILocation(line: 193, column: 9, scope: !180)
!230 = !DILocation(line: 193, column: 12, scope: !180)
!231 = !DILocation(line: 194, column: 16, scope: !232)
!232 = distinct !DILexicalBlock(scope: !180, file: !2, line: 194, column: 7)
!233 = !DILocation(line: 194, column: 14, scope: !232)
!234 = !DILocation(line: 194, column: 12, scope: !232)
!235 = !DILocation(line: 194, column: 23, scope: !236)
!236 = distinct !DILexicalBlock(scope: !232, file: !2, line: 194, column: 7)
!237 = !DILocation(line: 194, column: 22, scope: !236)
!238 = !DILocation(line: 194, column: 25, scope: !236)
!239 = !DILocation(line: 194, column: 29, scope: !236)
!240 = !DILocation(line: 194, column: 28, scope: !236)
!241 = !DILocation(line: 194, column: 31, scope: !236)
!242 = !DILocation(line: 0, scope: !236)
!243 = !DILocation(line: 194, column: 7, scope: !232)
!244 = !DILocation(line: 196, column: 16, scope: !245)
!245 = distinct !DILexicalBlock(scope: !246, file: !2, line: 196, column: 15)
!246 = distinct !DILexicalBlock(scope: !236, file: !2, line: 195, column: 9)
!247 = !DILocation(line: 196, column: 15, scope: !245)
!248 = !DILocation(line: 196, column: 18, scope: !245)
!249 = !DILocation(line: 196, column: 26, scope: !245)
!250 = !DILocation(line: 196, column: 31, scope: !245)
!251 = !DILocation(line: 196, column: 33, scope: !245)
!252 = !DILocation(line: 196, column: 29, scope: !245)
!253 = !DILocation(line: 196, column: 38, scope: !245)
!254 = !DILocation(line: 197, column: 14, scope: !245)
!255 = !DILocation(line: 197, column: 13, scope: !245)
!256 = !DILocation(line: 198, column: 19, scope: !246)
!257 = !DILocation(line: 198, column: 18, scope: !246)
!258 = !DILocation(line: 198, column: 13, scope: !246)
!259 = !DILocation(line: 198, column: 16, scope: !246)
!260 = !DILocation(line: 199, column: 9, scope: !246)
!261 = !DILocation(line: 194, column: 40, scope: !236)
!262 = !DILocation(line: 194, column: 7, scope: !236)
!263 = distinct !{!263, !243, !264, !219}
!264 = !DILocation(line: 199, column: 9, scope: !232)
!265 = !DILocation(line: 202, column: 13, scope: !266)
!266 = distinct !DILexicalBlock(scope: !180, file: !2, line: 202, column: 11)
!267 = !DILocation(line: 202, column: 12, scope: !266)
!268 = !DILocation(line: 202, column: 11, scope: !266)
!269 = !DILocation(line: 203, column: 9, scope: !266)
!270 = !DILocation(line: 204, column: 14, scope: !180)
!271 = !DILocation(line: 204, column: 16, scope: !180)
!272 = !DILocation(line: 204, column: 12, scope: !180)
!273 = distinct !{!273, !175, !274, !219}
!274 = !DILocation(line: 205, column: 5, scope: !89)
!275 = !DILocation(line: 208, column: 5, scope: !89)
!276 = !DILocation(line: 208, column: 8, scope: !89)
!277 = !DILocation(line: 211, column: 3, scope: !89)
!278 = !DILocation(line: 212, column: 3, scope: !89)
!279 = !DILocation(line: 214, column: 5, scope: !89)
!280 = !DILocation(line: 215, column: 7, scope: !281)
!281 = distinct !DILexicalBlock(scope: !89, file: !2, line: 215, column: 7)
!282 = !DILocation(line: 217, column: 7, scope: !283)
!283 = distinct !DILexicalBlock(scope: !281, file: !2, line: 216, column: 3)
!284 = !DILocation(line: 218, column: 8, scope: !283)
!285 = !DILocation(line: 219, column: 7, scope: !283)
!286 = !DILocation(line: 220, column: 7, scope: !283)
!287 = !DILocation(line: 221, column: 9, scope: !283)
!288 = !DILocation(line: 222, column: 3, scope: !283)
!289 = !DILocation(line: 223, column: 13, scope: !89)
!290 = !DILocation(line: 223, column: 17, scope: !89)
!291 = !DILocation(line: 223, column: 15, scope: !89)
!292 = !DILocation(line: 223, column: 10, scope: !89)
!293 = !DILocation(line: 229, column: 7, scope: !294)
!294 = distinct !DILexicalBlock(scope: !89, file: !2, line: 229, column: 7)
!295 = !DILocation(line: 230, column: 18, scope: !294)
!296 = !DILocation(line: 229, column: 49, scope: !294)
!297 = !DILocation(line: 229, column: 16, scope: !294)
!298 = !DILocation(line: 229, column: 14, scope: !294)
!299 = !DILocation(line: 231, column: 11, scope: !300)
!300 = distinct !DILexicalBlock(scope: !294, file: !2, line: 230, column: 52)
!301 = !DILocation(line: 231, column: 5, scope: !300)
!302 = !DILocation(line: 232, column: 5, scope: !300)
!303 = !DILocation(line: 236, column: 20, scope: !89)
!304 = !DILocation(line: 236, column: 14, scope: !89)
!305 = !DILocation(line: 236, column: 4, scope: !89)
!306 = !DILocation(line: 236, column: 12, scope: !89)
!307 = !DILocation(line: 237, column: 11, scope: !89)
!308 = !DILocation(line: 237, column: 4, scope: !89)
!309 = !DILocation(line: 237, column: 9, scope: !89)
!310 = !DILocation(line: 239, column: 3, scope: !89)
!311 = !DILocation(line: 240, column: 1, scope: !89)
