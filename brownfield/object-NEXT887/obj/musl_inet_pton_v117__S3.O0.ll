; ModuleID = 'musl_inet_pton_v117__S3.c'
source_filename = "musl_inet_pton_v117__S3.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @inet_pton(i32 noundef %af, ptr noalias noundef %s, ptr noalias noundef %a0) #0 !dbg !14 {
entry:
  %retval = alloca i32, align 4
  %af.addr = alloca i32, align 4
  %s.addr = alloca ptr, align 8
  %a0.addr = alloca ptr, align 8
  %ip = alloca [8 x i16], align 2
  %a = alloca ptr, align 8
  %i = alloca i32, align 4
  %j = alloca i32, align 4
  %v = alloca i32, align 4
  %d = alloca i32, align 4
  %brk = alloca i32, align 4
  %need_v4 = alloca i32, align 4
  store i32 %af, ptr %af.addr, align 4
    #dbg_declare(ptr %af.addr, !23, !DIExpression(), !24)
  store ptr %s, ptr %s.addr, align 8
    #dbg_declare(ptr %s.addr, !25, !DIExpression(), !26)
  store ptr %a0, ptr %a0.addr, align 8
    #dbg_declare(ptr %a0.addr, !27, !DIExpression(), !28)
    #dbg_declare(ptr %ip, !29, !DIExpression(), !36)
    #dbg_declare(ptr %a, !37, !DIExpression(), !40)
  %0 = load ptr, ptr %a0.addr, align 8, !dbg !41
  store ptr %0, ptr %a, align 8, !dbg !40
    #dbg_declare(ptr %i, !42, !DIExpression(), !43)
    #dbg_declare(ptr %j, !44, !DIExpression(), !45)
    #dbg_declare(ptr %v, !46, !DIExpression(), !47)
    #dbg_declare(ptr %d, !48, !DIExpression(), !49)
  store i32 0, ptr %d, align 4, !dbg !49
    #dbg_declare(ptr %brk, !50, !DIExpression(), !51)
  store i32 -1, ptr %brk, align 4, !dbg !51
    #dbg_declare(ptr %need_v4, !52, !DIExpression(), !53)
  store i32 0, ptr %need_v4, align 4, !dbg !53
  %1 = load i32, ptr %af.addr, align 4, !dbg !54
  %cmp = icmp eq i32 %1, 2, !dbg !56
  br i1 %cmp, label %if.then, label %if.else, !dbg !56

if.then:                                          ; preds = %entry
  store i32 0, ptr %i, align 4, !dbg !57
  br label %for.cond, !dbg !60

for.cond:                                         ; preds = %for.inc44, %if.then
  %2 = load i32, ptr %i, align 4, !dbg !61
  %cmp1 = icmp slt i32 %2, 4, !dbg !63
  br i1 %cmp1, label %for.body, label %for.end46, !dbg !64

for.body:                                         ; preds = %for.cond
  store i32 0, ptr %j, align 4, !dbg !65
  store i32 0, ptr %v, align 4, !dbg !68
  br label %for.cond2, !dbg !69

for.cond2:                                        ; preds = %for.inc, %for.body
  %3 = load i32, ptr %j, align 4, !dbg !70
  %cmp3 = icmp slt i32 %3, 3, !dbg !72
  br i1 %cmp3, label %land.rhs, label %land.end, !dbg !73

land.rhs:                                         ; preds = %for.cond2
  %4 = load ptr, ptr %s.addr, align 8, !dbg !74
  %5 = load i32, ptr %j, align 4, !dbg !75
  %idxprom = sext i32 %5 to i64, !dbg !74
  %arrayidx = getelementptr inbounds i8, ptr %4, i64 %idxprom, !dbg !74
  %6 = load i8, ptr %arrayidx, align 1, !dbg !74
  %conv = sext i8 %6 to i32, !dbg !76
  %sub = sub i32 %conv, 48, !dbg !77
  %cmp4 = icmp ult i32 %sub, 10, !dbg !78
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond2
  %7 = phi i1 [ false, %for.cond2 ], [ %cmp4, %land.rhs ], !dbg !79
  br i1 %7, label %for.body6, label %for.end, !dbg !80

for.body6:                                        ; preds = %land.end
  %8 = load i32, ptr %v, align 4, !dbg !81
  %mul = mul nsw i32 10, %8, !dbg !82
  %9 = load ptr, ptr %s.addr, align 8, !dbg !83
  %10 = load i32, ptr %j, align 4, !dbg !84
  %idxprom7 = sext i32 %10 to i64, !dbg !83
  %arrayidx8 = getelementptr inbounds i8, ptr %9, i64 %idxprom7, !dbg !83
  %11 = load i8, ptr %arrayidx8, align 1, !dbg !83
  %conv9 = sext i8 %11 to i32, !dbg !83
  %add = add nsw i32 %mul, %conv9, !dbg !85
  %sub10 = sub nsw i32 %add, 48, !dbg !86
  store i32 %sub10, ptr %v, align 4, !dbg !87
  br label %for.inc, !dbg !88

for.inc:                                          ; preds = %for.body6
  %12 = load i32, ptr %j, align 4, !dbg !89
  %inc = add nsw i32 %12, 1, !dbg !89
  store i32 %inc, ptr %j, align 4, !dbg !89
  br label %for.cond2, !dbg !90, !llvm.loop !91

for.end:                                          ; preds = %land.end
  %13 = load i32, ptr %j, align 4, !dbg !94
  %cmp11 = icmp eq i32 %13, 0, !dbg !96
  br i1 %cmp11, label %if.then22, label %lor.lhs.false, !dbg !97

lor.lhs.false:                                    ; preds = %for.end
  %14 = load i32, ptr %j, align 4, !dbg !98
  %cmp13 = icmp sgt i32 %14, 1, !dbg !99
  br i1 %cmp13, label %land.lhs.true, label %lor.lhs.false19, !dbg !100

land.lhs.true:                                    ; preds = %lor.lhs.false
  %15 = load ptr, ptr %s.addr, align 8, !dbg !101
  %arrayidx15 = getelementptr inbounds i8, ptr %15, i64 0, !dbg !101
  %16 = load i8, ptr %arrayidx15, align 1, !dbg !101
  %conv16 = sext i8 %16 to i32, !dbg !101
  %cmp17 = icmp eq i32 %conv16, 48, !dbg !102
  br i1 %cmp17, label %if.then22, label %lor.lhs.false19, !dbg !103

lor.lhs.false19:                                  ; preds = %land.lhs.true, %lor.lhs.false
  %17 = load i32, ptr %v, align 4, !dbg !104
  %cmp20 = icmp sgt i32 %17, 255, !dbg !105
  br i1 %cmp20, label %if.then22, label %if.end, !dbg !103

if.then22:                                        ; preds = %lor.lhs.false19, %land.lhs.true, %for.end
  store i32 0, ptr %retval, align 4, !dbg !106
  br label %return, !dbg !106

if.end:                                           ; preds = %lor.lhs.false19
  %18 = load i32, ptr %v, align 4, !dbg !107
  %conv23 = trunc i32 %18 to i8, !dbg !107
  %19 = load ptr, ptr %a, align 8, !dbg !108
  %20 = load i32, ptr %i, align 4, !dbg !109
  %idxprom24 = sext i32 %20 to i64, !dbg !108
  %arrayidx25 = getelementptr inbounds i8, ptr %19, i64 %idxprom24, !dbg !108
  store i8 %conv23, ptr %arrayidx25, align 1, !dbg !110
  %21 = load ptr, ptr %s.addr, align 8, !dbg !111
  %22 = load i32, ptr %j, align 4, !dbg !113
  %idxprom26 = sext i32 %22 to i64, !dbg !111
  %arrayidx27 = getelementptr inbounds i8, ptr %21, i64 %idxprom26, !dbg !111
  %23 = load i8, ptr %arrayidx27, align 1, !dbg !111
  %conv28 = sext i8 %23 to i32, !dbg !111
  %cmp29 = icmp eq i32 %conv28, 0, !dbg !114
  br i1 %cmp29, label %land.lhs.true31, label %if.end35, !dbg !115

land.lhs.true31:                                  ; preds = %if.end
  %24 = load i32, ptr %i, align 4, !dbg !116
  %cmp32 = icmp eq i32 %24, 3, !dbg !117
  br i1 %cmp32, label %if.then34, label %if.end35, !dbg !115

if.then34:                                        ; preds = %land.lhs.true31
  store i32 1, ptr %retval, align 4, !dbg !118
  br label %return, !dbg !118

if.end35:                                         ; preds = %land.lhs.true31, %if.end
  %25 = load ptr, ptr %s.addr, align 8, !dbg !119
  %26 = load i32, ptr %j, align 4, !dbg !121
  %idxprom36 = sext i32 %26 to i64, !dbg !119
  %arrayidx37 = getelementptr inbounds i8, ptr %25, i64 %idxprom36, !dbg !119
  %27 = load i8, ptr %arrayidx37, align 1, !dbg !119
  %conv38 = sext i8 %27 to i32, !dbg !119
  %cmp39 = icmp ne i32 %conv38, 46, !dbg !122
  br i1 %cmp39, label %if.then41, label %if.end42, !dbg !122

if.then41:                                        ; preds = %if.end35
  store i32 0, ptr %retval, align 4, !dbg !123
  br label %return, !dbg !123

if.end42:                                         ; preds = %if.end35
  %28 = load i32, ptr %j, align 4, !dbg !124
  %add43 = add nsw i32 %28, 1, !dbg !125
  %29 = load ptr, ptr %s.addr, align 8, !dbg !126
  %idx.ext = sext i32 %add43 to i64, !dbg !126
  %add.ptr = getelementptr inbounds i8, ptr %29, i64 %idx.ext, !dbg !126
  store ptr %add.ptr, ptr %s.addr, align 8, !dbg !126
  br label %for.inc44, !dbg !127

for.inc44:                                        ; preds = %if.end42
  %30 = load i32, ptr %i, align 4, !dbg !128
  %inc45 = add nsw i32 %30, 1, !dbg !128
  store i32 %inc45, ptr %i, align 4, !dbg !128
  br label %for.cond, !dbg !129, !llvm.loop !130

for.end46:                                        ; preds = %for.cond
  store i32 0, ptr %retval, align 4, !dbg !132
  br label %return, !dbg !132

if.else:                                          ; preds = %entry
  %31 = load i32, ptr %af.addr, align 4, !dbg !133
  %cmp47 = icmp ne i32 %31, 30, !dbg !135
  br i1 %cmp47, label %if.then49, label %if.end50, !dbg !135

if.then49:                                        ; preds = %if.else
  %call = call ptr @__error(), !dbg !136
  store i32 47, ptr %call, align 4, !dbg !138
  store i32 -1, ptr %retval, align 4, !dbg !139
  br label %return, !dbg !139

if.end50:                                         ; preds = %if.else
  br label %if.end51

if.end51:                                         ; preds = %if.end50
  %32 = load ptr, ptr %s.addr, align 8, !dbg !140
  %33 = load i8, ptr %32, align 1, !dbg !142
  %conv52 = sext i8 %33 to i32, !dbg !142
  %cmp53 = icmp eq i32 %conv52, 58, !dbg !143
  br i1 %cmp53, label %land.lhs.true55, label %if.end60, !dbg !144

land.lhs.true55:                                  ; preds = %if.end51
  %34 = load ptr, ptr %s.addr, align 8, !dbg !145
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %34, i32 1, !dbg !145
  store ptr %incdec.ptr, ptr %s.addr, align 8, !dbg !145
  %35 = load i8, ptr %incdec.ptr, align 1, !dbg !146
  %conv56 = sext i8 %35 to i32, !dbg !146
  %cmp57 = icmp ne i32 %conv56, 58, !dbg !147
  br i1 %cmp57, label %if.then59, label %if.end60, !dbg !144

if.then59:                                        ; preds = %land.lhs.true55
  store i32 0, ptr %retval, align 4, !dbg !148
  br label %return, !dbg !148

if.end60:                                         ; preds = %land.lhs.true55, %if.end51
  store i32 0, ptr %i, align 4, !dbg !149
  br label %for.cond61, !dbg !151

for.cond61:                                       ; preds = %for.inc161, %if.end60
  %36 = load ptr, ptr %s.addr, align 8, !dbg !152
  %arrayidx62 = getelementptr inbounds i8, ptr %36, i64 0, !dbg !152
  %37 = load i8, ptr %arrayidx62, align 1, !dbg !152
  %conv63 = sext i8 %37 to i32, !dbg !152
  %cmp64 = icmp eq i32 %conv63, 58, !dbg !156
  br i1 %cmp64, label %land.lhs.true66, label %if.end75, !dbg !157

land.lhs.true66:                                  ; preds = %for.cond61
  %38 = load i32, ptr %brk, align 4, !dbg !158
  %cmp67 = icmp slt i32 %38, 0, !dbg !159
  br i1 %cmp67, label %if.then69, label %if.end75, !dbg !157

if.then69:                                        ; preds = %land.lhs.true66
  %39 = load i32, ptr %i, align 4, !dbg !160
  store i32 %39, ptr %brk, align 4, !dbg !162
  %40 = load i32, ptr %i, align 4, !dbg !163
  %idxprom70 = sext i32 %40 to i64, !dbg !164
  %arrayidx71 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom70, !dbg !164
  store i16 0, ptr %arrayidx71, align 2, !dbg !165
  %41 = load ptr, ptr %s.addr, align 8, !dbg !166
  %incdec.ptr72 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !166
  store ptr %incdec.ptr72, ptr %s.addr, align 8, !dbg !166
  %42 = load i8, ptr %incdec.ptr72, align 1, !dbg !168
  %tobool = icmp ne i8 %42, 0, !dbg !168
  br i1 %tobool, label %if.end74, label %if.then73, !dbg !169

if.then73:                                        ; preds = %if.then69
  br label %for.end163, !dbg !170

if.end74:                                         ; preds = %if.then69
  br label %for.inc161, !dbg !171

if.end75:                                         ; preds = %land.lhs.true66, %for.cond61
  store i32 0, ptr %j, align 4, !dbg !172
  store i32 0, ptr %v, align 4, !dbg !174
  br label %for.cond76, !dbg !175

for.cond76:                                       ; preds = %for.inc112, %if.end75
  %43 = load i32, ptr %j, align 4, !dbg !176
  %cmp77 = icmp slt i32 %43, 4, !dbg !178
  br i1 %cmp77, label %land.rhs79, label %land.end108, !dbg !179

land.rhs79:                                       ; preds = %for.cond76
  %44 = load ptr, ptr %s.addr, align 8, !dbg !180
  %45 = load i32, ptr %j, align 4, !dbg !181
  %idxprom80 = sext i32 %45 to i64, !dbg !180
  %arrayidx81 = getelementptr inbounds i8, ptr %44, i64 %idxprom80, !dbg !180
  %46 = load i8, ptr %arrayidx81, align 1, !dbg !180
  %conv82 = sext i8 %46 to i32, !dbg !182
  %sub83 = sub i32 %conv82, 48, !dbg !183
  %cmp84 = icmp ult i32 %sub83, 10, !dbg !184
  br i1 %cmp84, label %cond.true, label %cond.false, !dbg !185

cond.true:                                        ; preds = %land.rhs79
  %47 = load ptr, ptr %s.addr, align 8, !dbg !186
  %48 = load i32, ptr %j, align 4, !dbg !187
  %idxprom86 = sext i32 %48 to i64, !dbg !186
  %arrayidx87 = getelementptr inbounds i8, ptr %47, i64 %idxprom86, !dbg !186
  %49 = load i8, ptr %arrayidx87, align 1, !dbg !186
  %conv88 = sext i8 %49 to i32, !dbg !188
  %sub89 = sub i32 %conv88, 48, !dbg !189
  br label %cond.end104, !dbg !185

cond.false:                                       ; preds = %land.rhs79
  %50 = load ptr, ptr %s.addr, align 8, !dbg !190
  %51 = load i32, ptr %j, align 4, !dbg !191
  %idxprom90 = sext i32 %51 to i64, !dbg !190
  %arrayidx91 = getelementptr inbounds i8, ptr %50, i64 %idxprom90, !dbg !190
  %52 = load i8, ptr %arrayidx91, align 1, !dbg !190
  %conv92 = sext i8 %52 to i32, !dbg !192
  %or = or i32 %conv92, 32, !dbg !193
  %sub93 = sub i32 %or, 97, !dbg !194
  %cmp94 = icmp ult i32 %sub93, 6, !dbg !195
  br i1 %cmp94, label %cond.true96, label %cond.false103, !dbg !196

cond.true96:                                      ; preds = %cond.false
  %53 = load ptr, ptr %s.addr, align 8, !dbg !197
  %54 = load i32, ptr %j, align 4, !dbg !198
  %idxprom97 = sext i32 %54 to i64, !dbg !197
  %arrayidx98 = getelementptr inbounds i8, ptr %53, i64 %idxprom97, !dbg !197
  %55 = load i8, ptr %arrayidx98, align 1, !dbg !197
  %conv99 = sext i8 %55 to i32, !dbg !199
  %or100 = or i32 %conv99, 32, !dbg !200
  %sub101 = sub i32 %or100, 97, !dbg !201
  %add102 = add i32 %sub101, 10, !dbg !202
  br label %cond.end, !dbg !196

cond.false103:                                    ; preds = %cond.false
  br label %cond.end, !dbg !196

cond.end:                                         ; preds = %cond.false103, %cond.true96
  %cond = phi i32 [ %add102, %cond.true96 ], [ -1, %cond.false103 ], !dbg !196
  br label %cond.end104, !dbg !185

cond.end104:                                      ; preds = %cond.end, %cond.true
  %cond105 = phi i32 [ %sub89, %cond.true ], [ %cond, %cond.end ], !dbg !185
  store i32 %cond105, ptr %d, align 4, !dbg !203
  %cmp106 = icmp sge i32 %cond105, 0, !dbg !204
  br label %land.end108

land.end108:                                      ; preds = %cond.end104, %for.cond76
  %56 = phi i1 [ false, %for.cond76 ], [ %cmp106, %cond.end104 ], !dbg !205
  br i1 %56, label %for.body109, label %for.end114, !dbg !206

for.body109:                                      ; preds = %land.end108
  %57 = load i32, ptr %v, align 4, !dbg !207
  %mul110 = mul nsw i32 16, %57, !dbg !208
  %58 = load i32, ptr %d, align 4, !dbg !209
  %add111 = add nsw i32 %mul110, %58, !dbg !210
  store i32 %add111, ptr %v, align 4, !dbg !211
  br label %for.inc112, !dbg !212

for.inc112:                                       ; preds = %for.body109
  %59 = load i32, ptr %j, align 4, !dbg !213
  %inc113 = add nsw i32 %59, 1, !dbg !213
  store i32 %inc113, ptr %j, align 4, !dbg !213
  br label %for.cond76, !dbg !214, !llvm.loop !215

for.end114:                                       ; preds = %land.end108
  %60 = load i32, ptr %j, align 4, !dbg !217
  %cmp115 = icmp eq i32 %60, 0, !dbg !219
  br i1 %cmp115, label %if.then117, label %if.end118, !dbg !219

if.then117:                                       ; preds = %for.end114
  store i32 0, ptr %retval, align 4, !dbg !220
  br label %return, !dbg !220

if.end118:                                        ; preds = %for.end114
  %61 = load i32, ptr %v, align 4, !dbg !221
  %conv119 = trunc i32 %61 to i16, !dbg !221
  %62 = load i32, ptr %i, align 4, !dbg !222
  %idxprom120 = sext i32 %62 to i64, !dbg !223
  %arrayidx121 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom120, !dbg !223
  store i16 %conv119, ptr %arrayidx121, align 2, !dbg !224
  %63 = load ptr, ptr %s.addr, align 8, !dbg !225
  %64 = load i32, ptr %j, align 4, !dbg !227
  %idxprom122 = sext i32 %64 to i64, !dbg !225
  %arrayidx123 = getelementptr inbounds i8, ptr %63, i64 %idxprom122, !dbg !225
  %65 = load i8, ptr %arrayidx123, align 1, !dbg !225
  %tobool124 = icmp ne i8 %65, 0, !dbg !225
  br i1 %tobool124, label %if.end132, label %land.lhs.true125, !dbg !228

land.lhs.true125:                                 ; preds = %if.end118
  %66 = load i32, ptr %brk, align 4, !dbg !229
  %cmp126 = icmp sge i32 %66, 0, !dbg !230
  br i1 %cmp126, label %if.then131, label %lor.lhs.false128, !dbg !231

lor.lhs.false128:                                 ; preds = %land.lhs.true125
  %67 = load i32, ptr %i, align 4, !dbg !232
  %cmp129 = icmp eq i32 %67, 7, !dbg !233
  br i1 %cmp129, label %if.then131, label %if.end132, !dbg !228

if.then131:                                       ; preds = %lor.lhs.false128, %land.lhs.true125
  br label %for.end163, !dbg !234

if.end132:                                        ; preds = %lor.lhs.false128, %if.end118
  %68 = load i32, ptr %i, align 4, !dbg !235
  %cmp133 = icmp eq i32 %68, 7, !dbg !237
  br i1 %cmp133, label %if.then135, label %if.end136, !dbg !237

if.then135:                                       ; preds = %if.end132
  store i32 0, ptr %retval, align 4, !dbg !238
  br label %return, !dbg !238

if.end136:                                        ; preds = %if.end132
  %69 = load ptr, ptr %s.addr, align 8, !dbg !239
  %70 = load i32, ptr %j, align 4, !dbg !241
  %idxprom137 = sext i32 %70 to i64, !dbg !239
  %arrayidx138 = getelementptr inbounds i8, ptr %69, i64 %idxprom137, !dbg !239
  %71 = load i8, ptr %arrayidx138, align 1, !dbg !239
  %conv139 = sext i8 %71 to i32, !dbg !239
  %cmp140 = icmp ne i32 %conv139, 58, !dbg !242
  br i1 %cmp140, label %if.then142, label %if.end157, !dbg !242

if.then142:                                       ; preds = %if.end136
  %72 = load ptr, ptr %s.addr, align 8, !dbg !243
  %73 = load i32, ptr %j, align 4, !dbg !246
  %idxprom143 = sext i32 %73 to i64, !dbg !243
  %arrayidx144 = getelementptr inbounds i8, ptr %72, i64 %idxprom143, !dbg !243
  %74 = load i8, ptr %arrayidx144, align 1, !dbg !243
  %conv145 = sext i8 %74 to i32, !dbg !243
  %cmp146 = icmp ne i32 %conv145, 46, !dbg !247
  br i1 %cmp146, label %if.then154, label %lor.lhs.false148, !dbg !248

lor.lhs.false148:                                 ; preds = %if.then142
  %75 = load i32, ptr %i, align 4, !dbg !249
  %cmp149 = icmp slt i32 %75, 6, !dbg !250
  br i1 %cmp149, label %land.lhs.true151, label %if.end155, !dbg !251

land.lhs.true151:                                 ; preds = %lor.lhs.false148
  %76 = load i32, ptr %brk, align 4, !dbg !252
  %cmp152 = icmp slt i32 %76, 0, !dbg !253
  br i1 %cmp152, label %if.then154, label %if.end155, !dbg !248

if.then154:                                       ; preds = %land.lhs.true151, %if.then142
  store i32 0, ptr %retval, align 4, !dbg !254
  br label %return, !dbg !254

if.end155:                                        ; preds = %land.lhs.true151, %lor.lhs.false148
  store i32 1, ptr %need_v4, align 4, !dbg !255
  %77 = load i32, ptr %i, align 4, !dbg !256
  %inc156 = add nsw i32 %77, 1, !dbg !256
  store i32 %inc156, ptr %i, align 4, !dbg !256
  br label %for.end163, !dbg !257

if.end157:                                        ; preds = %if.end136
  %78 = load i32, ptr %j, align 4, !dbg !258
  %add158 = add nsw i32 %78, 1, !dbg !259
  %79 = load ptr, ptr %s.addr, align 8, !dbg !260
  %idx.ext159 = sext i32 %add158 to i64, !dbg !260
  %add.ptr160 = getelementptr inbounds i8, ptr %79, i64 %idx.ext159, !dbg !260
  store ptr %add.ptr160, ptr %s.addr, align 8, !dbg !260
  br label %for.inc161, !dbg !261

for.inc161:                                       ; preds = %if.end157, %if.end74
  %80 = load i32, ptr %i, align 4, !dbg !262
  %inc162 = add nsw i32 %80, 1, !dbg !262
  store i32 %inc162, ptr %i, align 4, !dbg !262
  br label %for.cond61, !dbg !263, !llvm.loop !264

for.end163:                                       ; preds = %if.end155, %if.then131, %if.then73
  %81 = load i32, ptr %brk, align 4, !dbg !267
  %cmp164 = icmp sge i32 %81, 0, !dbg !269
  br i1 %cmp164, label %if.then166, label %if.end198, !dbg !269

if.then166:                                       ; preds = %for.end163
  %arraydecay = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !270
  %82 = load i32, ptr %brk, align 4, !dbg !270
  %idx.ext167 = sext i32 %82 to i64, !dbg !270
  %add.ptr168 = getelementptr inbounds i16, ptr %arraydecay, i64 %idx.ext167, !dbg !270
  %add.ptr169 = getelementptr inbounds i16, ptr %add.ptr168, i64 7, !dbg !270
  %83 = load i32, ptr %i, align 4, !dbg !270
  %idx.ext170 = sext i32 %83 to i64, !dbg !270
  %idx.neg = sub i64 0, %idx.ext170, !dbg !270
  %add.ptr171 = getelementptr inbounds i16, ptr %add.ptr169, i64 %idx.neg, !dbg !270
  %arraydecay172 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !270
  %84 = load i32, ptr %brk, align 4, !dbg !270
  %idx.ext173 = sext i32 %84 to i64, !dbg !270
  %add.ptr174 = getelementptr inbounds i16, ptr %arraydecay172, i64 %idx.ext173, !dbg !270
  %85 = load i32, ptr %i, align 4, !dbg !270
  %add175 = add nsw i32 %85, 1, !dbg !270
  %86 = load i32, ptr %brk, align 4, !dbg !270
  %sub176 = sub nsw i32 %add175, %86, !dbg !270
  %mul177 = mul nsw i32 2, %sub176, !dbg !270
  %conv178 = sext i32 %mul177 to i64, !dbg !270
  %arraydecay179 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !270
  %87 = load i32, ptr %brk, align 4, !dbg !270
  %idx.ext180 = sext i32 %87 to i64, !dbg !270
  %add.ptr181 = getelementptr inbounds i16, ptr %arraydecay179, i64 %idx.ext180, !dbg !270
  %add.ptr182 = getelementptr inbounds i16, ptr %add.ptr181, i64 7, !dbg !270
  %88 = load i32, ptr %i, align 4, !dbg !270
  %idx.ext183 = sext i32 %88 to i64, !dbg !270
  %idx.neg184 = sub i64 0, %idx.ext183, !dbg !270
  %add.ptr185 = getelementptr inbounds i16, ptr %add.ptr182, i64 %idx.neg184, !dbg !270
  %89 = call i64 @llvm.objectsize.i64.p0(ptr %add.ptr185, i1 false, i1 true, i1 false), !dbg !270
  %call186 = call ptr @__memmove_chk(ptr noundef %add.ptr171, ptr noundef %add.ptr174, i64 noundef %conv178, i64 noundef %89) #4, !dbg !270
  store i32 0, ptr %j, align 4, !dbg !272
  br label %for.cond187, !dbg !274

for.cond187:                                      ; preds = %for.inc195, %if.then166
  %90 = load i32, ptr %j, align 4, !dbg !275
  %91 = load i32, ptr %i, align 4, !dbg !277
  %sub188 = sub nsw i32 7, %91, !dbg !278
  %cmp189 = icmp slt i32 %90, %sub188, !dbg !279
  br i1 %cmp189, label %for.body191, label %for.end197, !dbg !280

for.body191:                                      ; preds = %for.cond187
  %92 = load i32, ptr %brk, align 4, !dbg !281
  %93 = load i32, ptr %j, align 4, !dbg !282
  %add192 = add nsw i32 %92, %93, !dbg !283
  %idxprom193 = sext i32 %add192 to i64, !dbg !284
  %arrayidx194 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom193, !dbg !284
  store i16 0, ptr %arrayidx194, align 2, !dbg !285
  br label %for.inc195, !dbg !284

for.inc195:                                       ; preds = %for.body191
  %94 = load i32, ptr %j, align 4, !dbg !286
  %inc196 = add nsw i32 %94, 1, !dbg !286
  store i32 %inc196, ptr %j, align 4, !dbg !286
  br label %for.cond187, !dbg !287, !llvm.loop !288

for.end197:                                       ; preds = %for.cond187
  br label %if.end198, !dbg !290

if.end198:                                        ; preds = %for.end197, %for.end163
  store i32 0, ptr %j, align 4, !dbg !291
  br label %for.cond199, !dbg !293

for.cond199:                                      ; preds = %for.inc212, %if.end198
  %95 = load i32, ptr %j, align 4, !dbg !294
  %cmp200 = icmp slt i32 %95, 8, !dbg !296
  br i1 %cmp200, label %for.body202, label %for.end214, !dbg !297

for.body202:                                      ; preds = %for.cond199
  %96 = load i32, ptr %j, align 4, !dbg !298
  %idxprom203 = sext i32 %96 to i64, !dbg !300
  %arrayidx204 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom203, !dbg !300
  %97 = load i16, ptr %arrayidx204, align 2, !dbg !300
  %conv205 = zext i16 %97 to i32, !dbg !300
  %shr = ashr i32 %conv205, 8, !dbg !301
  %conv206 = trunc i32 %shr to i8, !dbg !300
  %98 = load ptr, ptr %a, align 8, !dbg !302
  %incdec.ptr207 = getelementptr inbounds nuw i8, ptr %98, i32 1, !dbg !302
  store ptr %incdec.ptr207, ptr %a, align 8, !dbg !302
  store i8 %conv206, ptr %98, align 1, !dbg !303
  %99 = load i32, ptr %j, align 4, !dbg !304
  %idxprom208 = sext i32 %99 to i64, !dbg !305
  %arrayidx209 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom208, !dbg !305
  %100 = load i16, ptr %arrayidx209, align 2, !dbg !305
  %conv210 = trunc i16 %100 to i8, !dbg !305
  %101 = load ptr, ptr %a, align 8, !dbg !306
  %incdec.ptr211 = getelementptr inbounds nuw i8, ptr %101, i32 1, !dbg !306
  store ptr %incdec.ptr211, ptr %a, align 8, !dbg !306
  store i8 %conv210, ptr %101, align 1, !dbg !307
  br label %for.inc212, !dbg !308

for.inc212:                                       ; preds = %for.body202
  %102 = load i32, ptr %j, align 4, !dbg !309
  %inc213 = add nsw i32 %102, 1, !dbg !309
  store i32 %inc213, ptr %j, align 4, !dbg !309
  br label %for.cond199, !dbg !310, !llvm.loop !311

for.end214:                                       ; preds = %for.cond199
  %103 = load i32, ptr %need_v4, align 4, !dbg !313
  %tobool215 = icmp ne i32 %103, 0, !dbg !313
  br i1 %tobool215, label %land.lhs.true216, label %if.end222, !dbg !315

land.lhs.true216:                                 ; preds = %for.end214
  %104 = load ptr, ptr %s.addr, align 8, !dbg !316
  %105 = load ptr, ptr %a, align 8, !dbg !317
  %add.ptr217 = getelementptr inbounds i8, ptr %105, i64 -4, !dbg !318
  %call218 = call i32 @inet_pton(i32 noundef 2, ptr noundef %104, ptr noundef %add.ptr217), !dbg !319
  %cmp219 = icmp sle i32 %call218, 0, !dbg !320
  br i1 %cmp219, label %if.then221, label %if.end222, !dbg !315

if.then221:                                       ; preds = %land.lhs.true216
  store i32 0, ptr %retval, align 4, !dbg !321
  br label %return, !dbg !321

if.end222:                                        ; preds = %land.lhs.true216, %for.end214
  store i32 1, ptr %retval, align 4, !dbg !322
  br label %return, !dbg !322

return:                                           ; preds = %if.end222, %if.then221, %if.then154, %if.then135, %if.then117, %if.then59, %if.then49, %for.end46, %if.then41, %if.then34, %if.then22
  %106 = load i32, ptr %retval, align 4, !dbg !323
  ret i32 %106, !dbg !323
}

declare ptr @__error() #1

; Function Attrs: nounwind
declare ptr @__memmove_chk(ptr noundef, ptr noundef, i64 noundef, i64 noundef) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.objectsize.i64.p0(ptr, i1 immarg, i1 immarg, i1 immarg) #3

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { nounwind "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!13}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "musl_inet_pton_v117__S3.c", directory: ".", checksumkind: CSK_MD5, checksum: "a9b804a4d9ee5495cb6d96269aa44f37")
!9 = !{!10, !11, !12}
!10 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!11 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!12 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "inet_pton", scope: !8, file: !8, line: 9, type: !15, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !22)
!15 = !DISubroutineType(types: !16)
!16 = !{!11, !11, !17, !21}
!17 = !DIDerivedType(tag: DW_TAG_restrict_type, baseType: !18)
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !19, size: 64)
!19 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !20)
!20 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!21 = !DIDerivedType(tag: DW_TAG_restrict_type, baseType: !12)
!22 = !{}
!23 = !DILocalVariable(name: "af", arg: 1, scope: !14, file: !8, line: 9, type: !11)
!24 = !DILocation(line: 9, column: 19, scope: !14)
!25 = !DILocalVariable(name: "s", arg: 2, scope: !14, file: !8, line: 9, type: !17)
!26 = !DILocation(line: 9, column: 44, scope: !14)
!27 = !DILocalVariable(name: "a0", arg: 3, scope: !14, file: !8, line: 9, type: !21)
!28 = !DILocation(line: 9, column: 62, scope: !14)
!29 = !DILocalVariable(name: "ip", scope: !14, file: !8, line: 11, type: !30)
!30 = !DICompositeType(tag: DW_TAG_array_type, baseType: !31, size: 128, elements: !34)
!31 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint16_t", file: !32, line: 31, baseType: !33)
!32 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint16_t.h", directory: "", checksumkind: CSK_MD5, checksum: "f0aa926da906b10566dd3171bf347ab7")
!33 = !DIBasicType(name: "unsigned short", size: 16, encoding: DW_ATE_unsigned)
!34 = !{!35}
!35 = !DISubrange(count: 8)
!36 = !DILocation(line: 11, column: 11, scope: !14)
!37 = !DILocalVariable(name: "a", scope: !14, file: !8, line: 12, type: !38)
!38 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !39, size: 64)
!39 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!40 = !DILocation(line: 12, column: 17, scope: !14)
!41 = !DILocation(line: 12, column: 21, scope: !14)
!42 = !DILocalVariable(name: "i", scope: !14, file: !8, line: 13, type: !11)
!43 = !DILocation(line: 13, column: 6, scope: !14)
!44 = !DILocalVariable(name: "j", scope: !14, file: !8, line: 13, type: !11)
!45 = !DILocation(line: 13, column: 9, scope: !14)
!46 = !DILocalVariable(name: "v", scope: !14, file: !8, line: 13, type: !11)
!47 = !DILocation(line: 13, column: 12, scope: !14)
!48 = !DILocalVariable(name: "d", scope: !14, file: !8, line: 13, type: !11)
!49 = !DILocation(line: 13, column: 15, scope: !14)
!50 = !DILocalVariable(name: "brk", scope: !14, file: !8, line: 13, type: !11)
!51 = !DILocation(line: 13, column: 20, scope: !14)
!52 = !DILocalVariable(name: "need_v4", scope: !14, file: !8, line: 13, type: !11)
!53 = !DILocation(line: 13, column: 28, scope: !14)
!54 = !DILocation(line: 15, column: 6, scope: !55)
!55 = distinct !DILexicalBlock(scope: !14, file: !8, line: 15, column: 6)
!56 = !DILocation(line: 15, column: 8, scope: !55)
!57 = !DILocation(line: 16, column: 9, scope: !58)
!58 = distinct !DILexicalBlock(scope: !59, file: !8, line: 16, column: 3)
!59 = distinct !DILexicalBlock(scope: !55, file: !8, line: 15, column: 19)
!60 = !DILocation(line: 16, column: 8, scope: !58)
!61 = !DILocation(line: 16, column: 13, scope: !62)
!62 = distinct !DILexicalBlock(scope: !58, file: !8, line: 16, column: 3)
!63 = !DILocation(line: 16, column: 14, scope: !62)
!64 = !DILocation(line: 16, column: 3, scope: !58)
!65 = !DILocation(line: 17, column: 12, scope: !66)
!66 = distinct !DILexicalBlock(scope: !67, file: !8, line: 17, column: 4)
!67 = distinct !DILexicalBlock(scope: !62, file: !8, line: 16, column: 23)
!68 = !DILocation(line: 17, column: 10, scope: !66)
!69 = !DILocation(line: 17, column: 9, scope: !66)
!70 = !DILocation(line: 17, column: 16, scope: !71)
!71 = distinct !DILexicalBlock(scope: !66, file: !8, line: 17, column: 4)
!72 = !DILocation(line: 17, column: 17, scope: !71)
!73 = !DILocation(line: 17, column: 20, scope: !71)
!74 = !DILocation(line: 17, column: 35, scope: !71)
!75 = !DILocation(line: 17, column: 37, scope: !71)
!76 = !DILocation(line: 17, column: 24, scope: !71)
!77 = !DILocation(line: 17, column: 40, scope: !71)
!78 = !DILocation(line: 17, column: 46, scope: !71)
!79 = !DILocation(line: 0, scope: !71)
!80 = !DILocation(line: 17, column: 4, scope: !66)
!81 = !DILocation(line: 18, column: 12, scope: !71)
!82 = !DILocation(line: 18, column: 11, scope: !71)
!83 = !DILocation(line: 18, column: 16, scope: !71)
!84 = !DILocation(line: 18, column: 18, scope: !71)
!85 = !DILocation(line: 18, column: 14, scope: !71)
!86 = !DILocation(line: 18, column: 20, scope: !71)
!87 = !DILocation(line: 18, column: 7, scope: !71)
!88 = !DILocation(line: 18, column: 5, scope: !71)
!89 = !DILocation(line: 17, column: 53, scope: !71)
!90 = !DILocation(line: 17, column: 4, scope: !71)
!91 = distinct !{!91, !80, !92, !93}
!92 = !DILocation(line: 18, column: 21, scope: !66)
!93 = !{!"llvm.loop.mustprogress"}
!94 = !DILocation(line: 19, column: 8, scope: !95)
!95 = distinct !DILexicalBlock(scope: !67, file: !8, line: 19, column: 8)
!96 = !DILocation(line: 19, column: 9, scope: !95)
!97 = !DILocation(line: 19, column: 13, scope: !95)
!98 = !DILocation(line: 19, column: 17, scope: !95)
!99 = !DILocation(line: 19, column: 18, scope: !95)
!100 = !DILocation(line: 19, column: 21, scope: !95)
!101 = !DILocation(line: 19, column: 24, scope: !95)
!102 = !DILocation(line: 19, column: 28, scope: !95)
!103 = !DILocation(line: 19, column: 35, scope: !95)
!104 = !DILocation(line: 19, column: 38, scope: !95)
!105 = !DILocation(line: 19, column: 39, scope: !95)
!106 = !DILocation(line: 19, column: 45, scope: !95)
!107 = !DILocation(line: 20, column: 11, scope: !67)
!108 = !DILocation(line: 20, column: 4, scope: !67)
!109 = !DILocation(line: 20, column: 6, scope: !67)
!110 = !DILocation(line: 20, column: 9, scope: !67)
!111 = !DILocation(line: 21, column: 8, scope: !112)
!112 = distinct !DILexicalBlock(scope: !67, file: !8, line: 21, column: 8)
!113 = !DILocation(line: 21, column: 10, scope: !112)
!114 = !DILocation(line: 21, column: 12, scope: !112)
!115 = !DILocation(line: 21, column: 16, scope: !112)
!116 = !DILocation(line: 21, column: 19, scope: !112)
!117 = !DILocation(line: 21, column: 20, scope: !112)
!118 = !DILocation(line: 21, column: 25, scope: !112)
!119 = !DILocation(line: 22, column: 8, scope: !120)
!120 = distinct !DILexicalBlock(scope: !67, file: !8, line: 22, column: 8)
!121 = !DILocation(line: 22, column: 10, scope: !120)
!122 = !DILocation(line: 22, column: 12, scope: !120)
!123 = !DILocation(line: 22, column: 19, scope: !120)
!124 = !DILocation(line: 23, column: 9, scope: !67)
!125 = !DILocation(line: 23, column: 10, scope: !67)
!126 = !DILocation(line: 23, column: 6, scope: !67)
!127 = !DILocation(line: 24, column: 3, scope: !67)
!128 = !DILocation(line: 16, column: 19, scope: !62)
!129 = !DILocation(line: 16, column: 3, scope: !62)
!130 = distinct !{!130, !64, !131, !93}
!131 = !DILocation(line: 24, column: 3, scope: !58)
!132 = !DILocation(line: 25, column: 3, scope: !59)
!133 = !DILocation(line: 26, column: 13, scope: !134)
!134 = distinct !DILexicalBlock(scope: !55, file: !8, line: 26, column: 13)
!135 = !DILocation(line: 26, column: 15, scope: !134)
!136 = !DILocation(line: 27, column: 3, scope: !137)
!137 = distinct !DILexicalBlock(scope: !134, file: !8, line: 26, column: 27)
!138 = !DILocation(line: 27, column: 9, scope: !137)
!139 = !DILocation(line: 28, column: 3, scope: !137)
!140 = !DILocation(line: 31, column: 7, scope: !141)
!141 = distinct !DILexicalBlock(scope: !14, file: !8, line: 31, column: 6)
!142 = !DILocation(line: 31, column: 6, scope: !141)
!143 = !DILocation(line: 31, column: 8, scope: !141)
!144 = !DILocation(line: 31, column: 14, scope: !141)
!145 = !DILocation(line: 31, column: 18, scope: !141)
!146 = !DILocation(line: 31, column: 17, scope: !141)
!147 = !DILocation(line: 31, column: 21, scope: !141)
!148 = !DILocation(line: 31, column: 28, scope: !141)
!149 = !DILocation(line: 33, column: 8, scope: !150)
!150 = distinct !DILexicalBlock(scope: !14, file: !8, line: 33, column: 2)
!151 = !DILocation(line: 33, column: 7, scope: !150)
!152 = !DILocation(line: 34, column: 7, scope: !153)
!153 = distinct !DILexicalBlock(scope: !154, file: !8, line: 34, column: 7)
!154 = distinct !DILexicalBlock(scope: !155, file: !8, line: 33, column: 19)
!155 = distinct !DILexicalBlock(scope: !150, file: !8, line: 33, column: 2)
!156 = !DILocation(line: 34, column: 11, scope: !153)
!157 = !DILocation(line: 34, column: 17, scope: !153)
!158 = !DILocation(line: 34, column: 20, scope: !153)
!159 = !DILocation(line: 34, column: 23, scope: !153)
!160 = !DILocation(line: 35, column: 8, scope: !161)
!161 = distinct !DILexicalBlock(scope: !153, file: !8, line: 34, column: 27)
!162 = !DILocation(line: 35, column: 7, scope: !161)
!163 = !DILocation(line: 36, column: 7, scope: !161)
!164 = !DILocation(line: 36, column: 4, scope: !161)
!165 = !DILocation(line: 36, column: 9, scope: !161)
!166 = !DILocation(line: 37, column: 10, scope: !167)
!167 = distinct !DILexicalBlock(scope: !161, file: !8, line: 37, column: 8)
!168 = !DILocation(line: 37, column: 9, scope: !167)
!169 = !DILocation(line: 37, column: 8, scope: !167)
!170 = !DILocation(line: 37, column: 15, scope: !167)
!171 = !DILocation(line: 38, column: 4, scope: !161)
!172 = !DILocation(line: 40, column: 11, scope: !173)
!173 = distinct !DILexicalBlock(scope: !154, file: !8, line: 40, column: 3)
!174 = !DILocation(line: 40, column: 9, scope: !173)
!175 = !DILocation(line: 40, column: 8, scope: !173)
!176 = !DILocation(line: 40, column: 15, scope: !177)
!177 = distinct !DILexicalBlock(scope: !173, file: !8, line: 40, column: 3)
!178 = !DILocation(line: 40, column: 16, scope: !177)
!179 = !DILocation(line: 40, column: 19, scope: !177)
!180 = !DILocation(line: 40, column: 37, scope: !177)
!181 = !DILocation(line: 40, column: 39, scope: !177)
!182 = !DILocation(line: 40, column: 27, scope: !177)
!183 = !DILocation(line: 40, column: 41, scope: !177)
!184 = !DILocation(line: 40, column: 45, scope: !177)
!185 = !DILocation(line: 40, column: 26, scope: !177)
!186 = !DILocation(line: 40, column: 68, scope: !177)
!187 = !DILocation(line: 40, column: 70, scope: !177)
!188 = !DILocation(line: 40, column: 58, scope: !177)
!189 = !DILocation(line: 40, column: 72, scope: !177)
!190 = !DILocation(line: 40, column: 93, scope: !177)
!191 = !DILocation(line: 40, column: 95, scope: !177)
!192 = !DILocation(line: 40, column: 83, scope: !177)
!193 = !DILocation(line: 40, column: 97, scope: !177)
!194 = !DILocation(line: 40, column: 101, scope: !177)
!195 = !DILocation(line: 40, column: 105, scope: !177)
!196 = !DILocation(line: 40, column: 81, scope: !177)
!197 = !DILocation(line: 40, column: 128, scope: !177)
!198 = !DILocation(line: 40, column: 130, scope: !177)
!199 = !DILocation(line: 40, column: 118, scope: !177)
!200 = !DILocation(line: 40, column: 132, scope: !177)
!201 = !DILocation(line: 40, column: 136, scope: !177)
!202 = !DILocation(line: 40, column: 140, scope: !177)
!203 = !DILocation(line: 40, column: 24, scope: !177)
!204 = !DILocation(line: 40, column: 152, scope: !177)
!205 = !DILocation(line: 0, scope: !177)
!206 = !DILocation(line: 40, column: 3, scope: !173)
!207 = !DILocation(line: 41, column: 9, scope: !177)
!208 = !DILocation(line: 41, column: 8, scope: !177)
!209 = !DILocation(line: 41, column: 11, scope: !177)
!210 = !DILocation(line: 41, column: 10, scope: !177)
!211 = !DILocation(line: 41, column: 5, scope: !177)
!212 = !DILocation(line: 41, column: 4, scope: !177)
!213 = !DILocation(line: 40, column: 158, scope: !177)
!214 = !DILocation(line: 40, column: 3, scope: !177)
!215 = distinct !{!215, !206, !216, !93}
!216 = !DILocation(line: 41, column: 11, scope: !173)
!217 = !DILocation(line: 42, column: 7, scope: !218)
!218 = distinct !DILexicalBlock(scope: !154, file: !8, line: 42, column: 7)
!219 = !DILocation(line: 42, column: 8, scope: !218)
!220 = !DILocation(line: 42, column: 13, scope: !218)
!221 = !DILocation(line: 43, column: 11, scope: !154)
!222 = !DILocation(line: 43, column: 6, scope: !154)
!223 = !DILocation(line: 43, column: 3, scope: !154)
!224 = !DILocation(line: 43, column: 9, scope: !154)
!225 = !DILocation(line: 44, column: 8, scope: !226)
!226 = distinct !DILexicalBlock(scope: !154, file: !8, line: 44, column: 7)
!227 = !DILocation(line: 44, column: 10, scope: !226)
!228 = !DILocation(line: 44, column: 13, scope: !226)
!229 = !DILocation(line: 44, column: 17, scope: !226)
!230 = !DILocation(line: 44, column: 20, scope: !226)
!231 = !DILocation(line: 44, column: 24, scope: !226)
!232 = !DILocation(line: 44, column: 27, scope: !226)
!233 = !DILocation(line: 44, column: 28, scope: !226)
!234 = !DILocation(line: 44, column: 34, scope: !226)
!235 = !DILocation(line: 45, column: 7, scope: !236)
!236 = distinct !DILexicalBlock(scope: !154, file: !8, line: 45, column: 7)
!237 = !DILocation(line: 45, column: 8, scope: !236)
!238 = !DILocation(line: 45, column: 13, scope: !236)
!239 = !DILocation(line: 46, column: 7, scope: !240)
!240 = distinct !DILexicalBlock(scope: !154, file: !8, line: 46, column: 7)
!241 = !DILocation(line: 46, column: 9, scope: !240)
!242 = !DILocation(line: 46, column: 11, scope: !240)
!243 = !DILocation(line: 47, column: 8, scope: !244)
!244 = distinct !DILexicalBlock(scope: !245, file: !8, line: 47, column: 8)
!245 = distinct !DILexicalBlock(scope: !240, file: !8, line: 46, column: 18)
!246 = !DILocation(line: 47, column: 10, scope: !244)
!247 = !DILocation(line: 47, column: 12, scope: !244)
!248 = !DILocation(line: 47, column: 18, scope: !244)
!249 = !DILocation(line: 47, column: 22, scope: !244)
!250 = !DILocation(line: 47, column: 23, scope: !244)
!251 = !DILocation(line: 47, column: 26, scope: !244)
!252 = !DILocation(line: 47, column: 29, scope: !244)
!253 = !DILocation(line: 47, column: 32, scope: !244)
!254 = !DILocation(line: 47, column: 37, scope: !244)
!255 = !DILocation(line: 48, column: 11, scope: !245)
!256 = !DILocation(line: 49, column: 5, scope: !245)
!257 = !DILocation(line: 50, column: 4, scope: !245)
!258 = !DILocation(line: 52, column: 8, scope: !154)
!259 = !DILocation(line: 52, column: 9, scope: !154)
!260 = !DILocation(line: 52, column: 5, scope: !154)
!261 = !DILocation(line: 53, column: 2, scope: !154)
!262 = !DILocation(line: 33, column: 15, scope: !155)
!263 = !DILocation(line: 33, column: 2, scope: !155)
!264 = distinct !{!264, !265, !266}
!265 = !DILocation(line: 33, column: 2, scope: !150)
!266 = !DILocation(line: 53, column: 2, scope: !150)
!267 = !DILocation(line: 54, column: 6, scope: !268)
!268 = distinct !DILexicalBlock(scope: !14, file: !8, line: 54, column: 6)
!269 = !DILocation(line: 54, column: 9, scope: !268)
!270 = !DILocation(line: 55, column: 3, scope: !271)
!271 = distinct !DILexicalBlock(scope: !268, file: !8, line: 54, column: 14)
!272 = !DILocation(line: 56, column: 9, scope: !273)
!273 = distinct !DILexicalBlock(scope: !271, file: !8, line: 56, column: 3)
!274 = !DILocation(line: 56, column: 8, scope: !273)
!275 = !DILocation(line: 56, column: 13, scope: !276)
!276 = distinct !DILexicalBlock(scope: !273, file: !8, line: 56, column: 3)
!277 = !DILocation(line: 56, column: 17, scope: !276)
!278 = !DILocation(line: 56, column: 16, scope: !276)
!279 = !DILocation(line: 56, column: 14, scope: !276)
!280 = !DILocation(line: 56, column: 3, scope: !273)
!281 = !DILocation(line: 56, column: 28, scope: !276)
!282 = !DILocation(line: 56, column: 32, scope: !276)
!283 = !DILocation(line: 56, column: 31, scope: !276)
!284 = !DILocation(line: 56, column: 25, scope: !276)
!285 = !DILocation(line: 56, column: 35, scope: !276)
!286 = !DILocation(line: 56, column: 21, scope: !276)
!287 = !DILocation(line: 56, column: 3, scope: !276)
!288 = distinct !{!288, !280, !289, !93}
!289 = !DILocation(line: 56, column: 37, scope: !273)
!290 = !DILocation(line: 57, column: 2, scope: !271)
!291 = !DILocation(line: 58, column: 8, scope: !292)
!292 = distinct !DILexicalBlock(scope: !14, file: !8, line: 58, column: 2)
!293 = !DILocation(line: 58, column: 7, scope: !292)
!294 = !DILocation(line: 58, column: 12, scope: !295)
!295 = distinct !DILexicalBlock(scope: !292, file: !8, line: 58, column: 2)
!296 = !DILocation(line: 58, column: 13, scope: !295)
!297 = !DILocation(line: 58, column: 2, scope: !292)
!298 = !DILocation(line: 59, column: 13, scope: !299)
!299 = distinct !DILexicalBlock(scope: !295, file: !8, line: 58, column: 22)
!300 = !DILocation(line: 59, column: 10, scope: !299)
!301 = !DILocation(line: 59, column: 15, scope: !299)
!302 = !DILocation(line: 59, column: 5, scope: !299)
!303 = !DILocation(line: 59, column: 8, scope: !299)
!304 = !DILocation(line: 60, column: 13, scope: !299)
!305 = !DILocation(line: 60, column: 10, scope: !299)
!306 = !DILocation(line: 60, column: 5, scope: !299)
!307 = !DILocation(line: 60, column: 8, scope: !299)
!308 = !DILocation(line: 61, column: 2, scope: !299)
!309 = !DILocation(line: 58, column: 18, scope: !295)
!310 = !DILocation(line: 58, column: 2, scope: !295)
!311 = distinct !{!311, !297, !312, !93}
!312 = !DILocation(line: 61, column: 2, scope: !292)
!313 = !DILocation(line: 62, column: 6, scope: !314)
!314 = distinct !DILexicalBlock(scope: !14, file: !8, line: 62, column: 6)
!315 = !DILocation(line: 62, column: 14, scope: !314)
!316 = !DILocation(line: 62, column: 44, scope: !314)
!317 = !DILocation(line: 62, column: 47, scope: !314)
!318 = !DILocation(line: 62, column: 48, scope: !314)
!319 = !DILocation(line: 62, column: 17, scope: !314)
!320 = !DILocation(line: 62, column: 52, scope: !314)
!321 = !DILocation(line: 62, column: 58, scope: !314)
!322 = !DILocation(line: 63, column: 2, scope: !14)
!323 = !DILocation(line: 64, column: 1, scope: !14)
