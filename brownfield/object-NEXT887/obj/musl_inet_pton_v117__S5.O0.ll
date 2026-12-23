; ModuleID = 'musl_inet_pton_v117__S5.c'
source_filename = "musl_inet_pton_v117__S5.c"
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
  store i32 -1, ptr %retval, align 4, !dbg !136
  br label %return, !dbg !136

if.end50:                                         ; preds = %if.else
  br label %if.end51

if.end51:                                         ; preds = %if.end50
  %32 = load ptr, ptr %s.addr, align 8, !dbg !138
  %33 = load i8, ptr %32, align 1, !dbg !140
  %conv52 = sext i8 %33 to i32, !dbg !140
  %cmp53 = icmp eq i32 %conv52, 58, !dbg !141
  br i1 %cmp53, label %land.lhs.true55, label %if.end60, !dbg !142

land.lhs.true55:                                  ; preds = %if.end51
  %34 = load ptr, ptr %s.addr, align 8, !dbg !143
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %34, i32 1, !dbg !143
  store ptr %incdec.ptr, ptr %s.addr, align 8, !dbg !143
  %35 = load i8, ptr %incdec.ptr, align 1, !dbg !144
  %conv56 = sext i8 %35 to i32, !dbg !144
  %cmp57 = icmp ne i32 %conv56, 58, !dbg !145
  br i1 %cmp57, label %if.then59, label %if.end60, !dbg !142

if.then59:                                        ; preds = %land.lhs.true55
  store i32 0, ptr %retval, align 4, !dbg !146
  br label %return, !dbg !146

if.end60:                                         ; preds = %land.lhs.true55, %if.end51
  store i32 0, ptr %i, align 4, !dbg !147
  br label %for.cond61, !dbg !149

for.cond61:                                       ; preds = %for.inc161, %if.end60
  %36 = load ptr, ptr %s.addr, align 8, !dbg !150
  %arrayidx62 = getelementptr inbounds i8, ptr %36, i64 0, !dbg !150
  %37 = load i8, ptr %arrayidx62, align 1, !dbg !150
  %conv63 = sext i8 %37 to i32, !dbg !150
  %cmp64 = icmp eq i32 %conv63, 58, !dbg !154
  br i1 %cmp64, label %land.lhs.true66, label %if.end75, !dbg !155

land.lhs.true66:                                  ; preds = %for.cond61
  %38 = load i32, ptr %brk, align 4, !dbg !156
  %cmp67 = icmp slt i32 %38, 0, !dbg !157
  br i1 %cmp67, label %if.then69, label %if.end75, !dbg !155

if.then69:                                        ; preds = %land.lhs.true66
  %39 = load i32, ptr %i, align 4, !dbg !158
  store i32 %39, ptr %brk, align 4, !dbg !160
  %40 = load i32, ptr %i, align 4, !dbg !161
  %idxprom70 = sext i32 %40 to i64, !dbg !162
  %arrayidx71 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom70, !dbg !162
  store i16 0, ptr %arrayidx71, align 2, !dbg !163
  %41 = load ptr, ptr %s.addr, align 8, !dbg !164
  %incdec.ptr72 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !164
  store ptr %incdec.ptr72, ptr %s.addr, align 8, !dbg !164
  %42 = load i8, ptr %incdec.ptr72, align 1, !dbg !166
  %tobool = icmp ne i8 %42, 0, !dbg !166
  br i1 %tobool, label %if.end74, label %if.then73, !dbg !167

if.then73:                                        ; preds = %if.then69
  br label %for.end163, !dbg !168

if.end74:                                         ; preds = %if.then69
  br label %for.inc161, !dbg !169

if.end75:                                         ; preds = %land.lhs.true66, %for.cond61
  store i32 0, ptr %j, align 4, !dbg !170
  store i32 0, ptr %v, align 4, !dbg !172
  br label %for.cond76, !dbg !173

for.cond76:                                       ; preds = %for.inc112, %if.end75
  %43 = load i32, ptr %j, align 4, !dbg !174
  %cmp77 = icmp slt i32 %43, 4, !dbg !176
  br i1 %cmp77, label %land.rhs79, label %land.end108, !dbg !177

land.rhs79:                                       ; preds = %for.cond76
  %44 = load ptr, ptr %s.addr, align 8, !dbg !178
  %45 = load i32, ptr %j, align 4, !dbg !179
  %idxprom80 = sext i32 %45 to i64, !dbg !178
  %arrayidx81 = getelementptr inbounds i8, ptr %44, i64 %idxprom80, !dbg !178
  %46 = load i8, ptr %arrayidx81, align 1, !dbg !178
  %conv82 = sext i8 %46 to i32, !dbg !180
  %sub83 = sub i32 %conv82, 48, !dbg !181
  %cmp84 = icmp ult i32 %sub83, 10, !dbg !182
  br i1 %cmp84, label %cond.true, label %cond.false, !dbg !183

cond.true:                                        ; preds = %land.rhs79
  %47 = load ptr, ptr %s.addr, align 8, !dbg !184
  %48 = load i32, ptr %j, align 4, !dbg !185
  %idxprom86 = sext i32 %48 to i64, !dbg !184
  %arrayidx87 = getelementptr inbounds i8, ptr %47, i64 %idxprom86, !dbg !184
  %49 = load i8, ptr %arrayidx87, align 1, !dbg !184
  %conv88 = sext i8 %49 to i32, !dbg !186
  %sub89 = sub i32 %conv88, 48, !dbg !187
  br label %cond.end104, !dbg !183

cond.false:                                       ; preds = %land.rhs79
  %50 = load ptr, ptr %s.addr, align 8, !dbg !188
  %51 = load i32, ptr %j, align 4, !dbg !189
  %idxprom90 = sext i32 %51 to i64, !dbg !188
  %arrayidx91 = getelementptr inbounds i8, ptr %50, i64 %idxprom90, !dbg !188
  %52 = load i8, ptr %arrayidx91, align 1, !dbg !188
  %conv92 = sext i8 %52 to i32, !dbg !190
  %or = or i32 %conv92, 32, !dbg !191
  %sub93 = sub i32 %or, 97, !dbg !192
  %cmp94 = icmp ult i32 %sub93, 6, !dbg !193
  br i1 %cmp94, label %cond.true96, label %cond.false103, !dbg !194

cond.true96:                                      ; preds = %cond.false
  %53 = load ptr, ptr %s.addr, align 8, !dbg !195
  %54 = load i32, ptr %j, align 4, !dbg !196
  %idxprom97 = sext i32 %54 to i64, !dbg !195
  %arrayidx98 = getelementptr inbounds i8, ptr %53, i64 %idxprom97, !dbg !195
  %55 = load i8, ptr %arrayidx98, align 1, !dbg !195
  %conv99 = sext i8 %55 to i32, !dbg !197
  %or100 = or i32 %conv99, 32, !dbg !198
  %sub101 = sub i32 %or100, 97, !dbg !199
  %add102 = add i32 %sub101, 10, !dbg !200
  br label %cond.end, !dbg !194

cond.false103:                                    ; preds = %cond.false
  br label %cond.end, !dbg !194

cond.end:                                         ; preds = %cond.false103, %cond.true96
  %cond = phi i32 [ %add102, %cond.true96 ], [ -1, %cond.false103 ], !dbg !194
  br label %cond.end104, !dbg !183

cond.end104:                                      ; preds = %cond.end, %cond.true
  %cond105 = phi i32 [ %sub89, %cond.true ], [ %cond, %cond.end ], !dbg !183
  store i32 %cond105, ptr %d, align 4, !dbg !201
  %cmp106 = icmp sge i32 %cond105, 0, !dbg !202
  br label %land.end108

land.end108:                                      ; preds = %cond.end104, %for.cond76
  %56 = phi i1 [ false, %for.cond76 ], [ %cmp106, %cond.end104 ], !dbg !203
  br i1 %56, label %for.body109, label %for.end114, !dbg !204

for.body109:                                      ; preds = %land.end108
  %57 = load i32, ptr %v, align 4, !dbg !205
  %mul110 = mul nsw i32 16, %57, !dbg !206
  %58 = load i32, ptr %d, align 4, !dbg !207
  %add111 = add nsw i32 %mul110, %58, !dbg !208
  store i32 %add111, ptr %v, align 4, !dbg !209
  br label %for.inc112, !dbg !210

for.inc112:                                       ; preds = %for.body109
  %59 = load i32, ptr %j, align 4, !dbg !211
  %inc113 = add nsw i32 %59, 1, !dbg !211
  store i32 %inc113, ptr %j, align 4, !dbg !211
  br label %for.cond76, !dbg !212, !llvm.loop !213

for.end114:                                       ; preds = %land.end108
  %60 = load i32, ptr %j, align 4, !dbg !215
  %cmp115 = icmp eq i32 %60, 0, !dbg !217
  br i1 %cmp115, label %if.then117, label %if.end118, !dbg !217

if.then117:                                       ; preds = %for.end114
  store i32 0, ptr %retval, align 4, !dbg !218
  br label %return, !dbg !218

if.end118:                                        ; preds = %for.end114
  %61 = load i32, ptr %v, align 4, !dbg !219
  %conv119 = trunc i32 %61 to i16, !dbg !219
  %62 = load i32, ptr %i, align 4, !dbg !220
  %idxprom120 = sext i32 %62 to i64, !dbg !221
  %arrayidx121 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom120, !dbg !221
  store i16 %conv119, ptr %arrayidx121, align 2, !dbg !222
  %63 = load ptr, ptr %s.addr, align 8, !dbg !223
  %64 = load i32, ptr %j, align 4, !dbg !225
  %idxprom122 = sext i32 %64 to i64, !dbg !223
  %arrayidx123 = getelementptr inbounds i8, ptr %63, i64 %idxprom122, !dbg !223
  %65 = load i8, ptr %arrayidx123, align 1, !dbg !223
  %tobool124 = icmp ne i8 %65, 0, !dbg !223
  br i1 %tobool124, label %if.end132, label %land.lhs.true125, !dbg !226

land.lhs.true125:                                 ; preds = %if.end118
  %66 = load i32, ptr %brk, align 4, !dbg !227
  %cmp126 = icmp sge i32 %66, 0, !dbg !228
  br i1 %cmp126, label %if.then131, label %lor.lhs.false128, !dbg !229

lor.lhs.false128:                                 ; preds = %land.lhs.true125
  %67 = load i32, ptr %i, align 4, !dbg !230
  %cmp129 = icmp eq i32 %67, 7, !dbg !231
  br i1 %cmp129, label %if.then131, label %if.end132, !dbg !226

if.then131:                                       ; preds = %lor.lhs.false128, %land.lhs.true125
  br label %for.end163, !dbg !232

if.end132:                                        ; preds = %lor.lhs.false128, %if.end118
  %68 = load i32, ptr %i, align 4, !dbg !233
  %cmp133 = icmp eq i32 %68, 7, !dbg !235
  br i1 %cmp133, label %if.then135, label %if.end136, !dbg !235

if.then135:                                       ; preds = %if.end132
  store i32 0, ptr %retval, align 4, !dbg !236
  br label %return, !dbg !236

if.end136:                                        ; preds = %if.end132
  %69 = load ptr, ptr %s.addr, align 8, !dbg !237
  %70 = load i32, ptr %j, align 4, !dbg !239
  %idxprom137 = sext i32 %70 to i64, !dbg !237
  %arrayidx138 = getelementptr inbounds i8, ptr %69, i64 %idxprom137, !dbg !237
  %71 = load i8, ptr %arrayidx138, align 1, !dbg !237
  %conv139 = sext i8 %71 to i32, !dbg !237
  %cmp140 = icmp ne i32 %conv139, 58, !dbg !240
  br i1 %cmp140, label %if.then142, label %if.end157, !dbg !240

if.then142:                                       ; preds = %if.end136
  %72 = load ptr, ptr %s.addr, align 8, !dbg !241
  %73 = load i32, ptr %j, align 4, !dbg !244
  %idxprom143 = sext i32 %73 to i64, !dbg !241
  %arrayidx144 = getelementptr inbounds i8, ptr %72, i64 %idxprom143, !dbg !241
  %74 = load i8, ptr %arrayidx144, align 1, !dbg !241
  %conv145 = sext i8 %74 to i32, !dbg !241
  %cmp146 = icmp ne i32 %conv145, 46, !dbg !245
  br i1 %cmp146, label %if.then154, label %lor.lhs.false148, !dbg !246

lor.lhs.false148:                                 ; preds = %if.then142
  %75 = load i32, ptr %i, align 4, !dbg !247
  %cmp149 = icmp slt i32 %75, 6, !dbg !248
  br i1 %cmp149, label %land.lhs.true151, label %if.end155, !dbg !249

land.lhs.true151:                                 ; preds = %lor.lhs.false148
  %76 = load i32, ptr %brk, align 4, !dbg !250
  %cmp152 = icmp slt i32 %76, 0, !dbg !251
  br i1 %cmp152, label %if.then154, label %if.end155, !dbg !246

if.then154:                                       ; preds = %land.lhs.true151, %if.then142
  store i32 0, ptr %retval, align 4, !dbg !252
  br label %return, !dbg !252

if.end155:                                        ; preds = %land.lhs.true151, %lor.lhs.false148
  store i32 1, ptr %need_v4, align 4, !dbg !253
  %77 = load i32, ptr %i, align 4, !dbg !254
  %inc156 = add nsw i32 %77, 1, !dbg !254
  store i32 %inc156, ptr %i, align 4, !dbg !254
  br label %for.end163, !dbg !255

if.end157:                                        ; preds = %if.end136
  %78 = load i32, ptr %j, align 4, !dbg !256
  %add158 = add nsw i32 %78, 1, !dbg !257
  %79 = load ptr, ptr %s.addr, align 8, !dbg !258
  %idx.ext159 = sext i32 %add158 to i64, !dbg !258
  %add.ptr160 = getelementptr inbounds i8, ptr %79, i64 %idx.ext159, !dbg !258
  store ptr %add.ptr160, ptr %s.addr, align 8, !dbg !258
  br label %for.inc161, !dbg !259

for.inc161:                                       ; preds = %if.end157, %if.end74
  %80 = load i32, ptr %i, align 4, !dbg !260
  %inc162 = add nsw i32 %80, 1, !dbg !260
  store i32 %inc162, ptr %i, align 4, !dbg !260
  br label %for.cond61, !dbg !261, !llvm.loop !262

for.end163:                                       ; preds = %if.end155, %if.then131, %if.then73
  %81 = load i32, ptr %brk, align 4, !dbg !265
  %cmp164 = icmp sge i32 %81, 0, !dbg !267
  br i1 %cmp164, label %if.then166, label %if.end193, !dbg !267

if.then166:                                       ; preds = %for.end163
  %82 = load i32, ptr %i, align 4, !dbg !268
  %83 = load i32, ptr %brk, align 4, !dbg !271
  %sub167 = sub nsw i32 %82, %83, !dbg !272
  store i32 %sub167, ptr %j, align 4, !dbg !273
  br label %for.cond168, !dbg !274

for.cond168:                                      ; preds = %for.inc180, %if.then166
  %84 = load i32, ptr %j, align 4, !dbg !275
  %cmp169 = icmp sge i32 %84, 0, !dbg !277
  br i1 %cmp169, label %for.body171, label %for.end181, !dbg !278

for.body171:                                      ; preds = %for.cond168
  %85 = load i32, ptr %brk, align 4, !dbg !279
  %86 = load i32, ptr %j, align 4, !dbg !280
  %add172 = add nsw i32 %85, %86, !dbg !281
  %idxprom173 = sext i32 %add172 to i64, !dbg !282
  %arrayidx174 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom173, !dbg !282
  %87 = load i16, ptr %arrayidx174, align 2, !dbg !282
  %88 = load i32, ptr %brk, align 4, !dbg !283
  %add175 = add nsw i32 %88, 7, !dbg !284
  %89 = load i32, ptr %i, align 4, !dbg !285
  %sub176 = sub nsw i32 %add175, %89, !dbg !286
  %90 = load i32, ptr %j, align 4, !dbg !287
  %add177 = add nsw i32 %sub176, %90, !dbg !288
  %idxprom178 = sext i32 %add177 to i64, !dbg !289
  %arrayidx179 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom178, !dbg !289
  store i16 %87, ptr %arrayidx179, align 2, !dbg !290
  br label %for.inc180, !dbg !289

for.inc180:                                       ; preds = %for.body171
  %91 = load i32, ptr %j, align 4, !dbg !291
  %dec = add nsw i32 %91, -1, !dbg !291
  store i32 %dec, ptr %j, align 4, !dbg !291
  br label %for.cond168, !dbg !292, !llvm.loop !293

for.end181:                                       ; preds = %for.cond168
  store i32 0, ptr %j, align 4, !dbg !295
  br label %for.cond182, !dbg !297

for.cond182:                                      ; preds = %for.inc190, %for.end181
  %92 = load i32, ptr %j, align 4, !dbg !298
  %93 = load i32, ptr %i, align 4, !dbg !300
  %sub183 = sub nsw i32 7, %93, !dbg !301
  %cmp184 = icmp slt i32 %92, %sub183, !dbg !302
  br i1 %cmp184, label %for.body186, label %for.end192, !dbg !303

for.body186:                                      ; preds = %for.cond182
  %94 = load i32, ptr %brk, align 4, !dbg !304
  %95 = load i32, ptr %j, align 4, !dbg !305
  %add187 = add nsw i32 %94, %95, !dbg !306
  %idxprom188 = sext i32 %add187 to i64, !dbg !307
  %arrayidx189 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom188, !dbg !307
  store i16 0, ptr %arrayidx189, align 2, !dbg !308
  br label %for.inc190, !dbg !307

for.inc190:                                       ; preds = %for.body186
  %96 = load i32, ptr %j, align 4, !dbg !309
  %inc191 = add nsw i32 %96, 1, !dbg !309
  store i32 %inc191, ptr %j, align 4, !dbg !309
  br label %for.cond182, !dbg !310, !llvm.loop !311

for.end192:                                       ; preds = %for.cond182
  br label %if.end193, !dbg !313

if.end193:                                        ; preds = %for.end192, %for.end163
  store i32 0, ptr %j, align 4, !dbg !314
  br label %for.cond194, !dbg !316

for.cond194:                                      ; preds = %for.inc207, %if.end193
  %97 = load i32, ptr %j, align 4, !dbg !317
  %cmp195 = icmp slt i32 %97, 8, !dbg !319
  br i1 %cmp195, label %for.body197, label %for.end209, !dbg !320

for.body197:                                      ; preds = %for.cond194
  %98 = load i32, ptr %j, align 4, !dbg !321
  %idxprom198 = sext i32 %98 to i64, !dbg !323
  %arrayidx199 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom198, !dbg !323
  %99 = load i16, ptr %arrayidx199, align 2, !dbg !323
  %conv200 = zext i16 %99 to i32, !dbg !323
  %shr = ashr i32 %conv200, 8, !dbg !324
  %conv201 = trunc i32 %shr to i8, !dbg !323
  %100 = load ptr, ptr %a, align 8, !dbg !325
  %incdec.ptr202 = getelementptr inbounds nuw i8, ptr %100, i32 1, !dbg !325
  store ptr %incdec.ptr202, ptr %a, align 8, !dbg !325
  store i8 %conv201, ptr %100, align 1, !dbg !326
  %101 = load i32, ptr %j, align 4, !dbg !327
  %idxprom203 = sext i32 %101 to i64, !dbg !328
  %arrayidx204 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom203, !dbg !328
  %102 = load i16, ptr %arrayidx204, align 2, !dbg !328
  %conv205 = trunc i16 %102 to i8, !dbg !328
  %103 = load ptr, ptr %a, align 8, !dbg !329
  %incdec.ptr206 = getelementptr inbounds nuw i8, ptr %103, i32 1, !dbg !329
  store ptr %incdec.ptr206, ptr %a, align 8, !dbg !329
  store i8 %conv205, ptr %103, align 1, !dbg !330
  br label %for.inc207, !dbg !331

for.inc207:                                       ; preds = %for.body197
  %104 = load i32, ptr %j, align 4, !dbg !332
  %inc208 = add nsw i32 %104, 1, !dbg !332
  store i32 %inc208, ptr %j, align 4, !dbg !332
  br label %for.cond194, !dbg !333, !llvm.loop !334

for.end209:                                       ; preds = %for.cond194
  %105 = load i32, ptr %need_v4, align 4, !dbg !336
  %tobool210 = icmp ne i32 %105, 0, !dbg !336
  br i1 %tobool210, label %land.lhs.true211, label %if.end216, !dbg !338

land.lhs.true211:                                 ; preds = %for.end209
  %106 = load ptr, ptr %s.addr, align 8, !dbg !339
  %107 = load ptr, ptr %a, align 8, !dbg !340
  %add.ptr212 = getelementptr inbounds i8, ptr %107, i64 -4, !dbg !341
  %call = call i32 @inet_pton(i32 noundef 2, ptr noundef %106, ptr noundef %add.ptr212), !dbg !342
  %cmp213 = icmp sle i32 %call, 0, !dbg !343
  br i1 %cmp213, label %if.then215, label %if.end216, !dbg !338

if.then215:                                       ; preds = %land.lhs.true211
  store i32 0, ptr %retval, align 4, !dbg !344
  br label %return, !dbg !344

if.end216:                                        ; preds = %land.lhs.true211, %for.end209
  store i32 1, ptr %retval, align 4, !dbg !345
  br label %return, !dbg !345

return:                                           ; preds = %if.end216, %if.then215, %if.then154, %if.then135, %if.then117, %if.then59, %if.then49, %for.end46, %if.then41, %if.then34, %if.then22
  %108 = load i32, ptr %retval, align 4, !dbg !346
  ret i32 %108, !dbg !346
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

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
!8 = !DIFile(filename: "musl_inet_pton_v117__S5.c", directory: ".", checksumkind: CSK_MD5, checksum: "d78052c3b9a66bc250560bf590d464e2")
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
!138 = !DILocation(line: 30, column: 7, scope: !139)
!139 = distinct !DILexicalBlock(scope: !14, file: !8, line: 30, column: 6)
!140 = !DILocation(line: 30, column: 6, scope: !139)
!141 = !DILocation(line: 30, column: 8, scope: !139)
!142 = !DILocation(line: 30, column: 14, scope: !139)
!143 = !DILocation(line: 30, column: 18, scope: !139)
!144 = !DILocation(line: 30, column: 17, scope: !139)
!145 = !DILocation(line: 30, column: 21, scope: !139)
!146 = !DILocation(line: 30, column: 28, scope: !139)
!147 = !DILocation(line: 32, column: 8, scope: !148)
!148 = distinct !DILexicalBlock(scope: !14, file: !8, line: 32, column: 2)
!149 = !DILocation(line: 32, column: 7, scope: !148)
!150 = !DILocation(line: 33, column: 7, scope: !151)
!151 = distinct !DILexicalBlock(scope: !152, file: !8, line: 33, column: 7)
!152 = distinct !DILexicalBlock(scope: !153, file: !8, line: 32, column: 19)
!153 = distinct !DILexicalBlock(scope: !148, file: !8, line: 32, column: 2)
!154 = !DILocation(line: 33, column: 11, scope: !151)
!155 = !DILocation(line: 33, column: 17, scope: !151)
!156 = !DILocation(line: 33, column: 20, scope: !151)
!157 = !DILocation(line: 33, column: 23, scope: !151)
!158 = !DILocation(line: 34, column: 8, scope: !159)
!159 = distinct !DILexicalBlock(scope: !151, file: !8, line: 33, column: 27)
!160 = !DILocation(line: 34, column: 7, scope: !159)
!161 = !DILocation(line: 35, column: 7, scope: !159)
!162 = !DILocation(line: 35, column: 4, scope: !159)
!163 = !DILocation(line: 35, column: 9, scope: !159)
!164 = !DILocation(line: 36, column: 10, scope: !165)
!165 = distinct !DILexicalBlock(scope: !159, file: !8, line: 36, column: 8)
!166 = !DILocation(line: 36, column: 9, scope: !165)
!167 = !DILocation(line: 36, column: 8, scope: !165)
!168 = !DILocation(line: 36, column: 15, scope: !165)
!169 = !DILocation(line: 37, column: 4, scope: !159)
!170 = !DILocation(line: 39, column: 11, scope: !171)
!171 = distinct !DILexicalBlock(scope: !152, file: !8, line: 39, column: 3)
!172 = !DILocation(line: 39, column: 9, scope: !171)
!173 = !DILocation(line: 39, column: 8, scope: !171)
!174 = !DILocation(line: 39, column: 15, scope: !175)
!175 = distinct !DILexicalBlock(scope: !171, file: !8, line: 39, column: 3)
!176 = !DILocation(line: 39, column: 16, scope: !175)
!177 = !DILocation(line: 39, column: 19, scope: !175)
!178 = !DILocation(line: 39, column: 37, scope: !175)
!179 = !DILocation(line: 39, column: 39, scope: !175)
!180 = !DILocation(line: 39, column: 27, scope: !175)
!181 = !DILocation(line: 39, column: 41, scope: !175)
!182 = !DILocation(line: 39, column: 45, scope: !175)
!183 = !DILocation(line: 39, column: 26, scope: !175)
!184 = !DILocation(line: 39, column: 68, scope: !175)
!185 = !DILocation(line: 39, column: 70, scope: !175)
!186 = !DILocation(line: 39, column: 58, scope: !175)
!187 = !DILocation(line: 39, column: 72, scope: !175)
!188 = !DILocation(line: 39, column: 93, scope: !175)
!189 = !DILocation(line: 39, column: 95, scope: !175)
!190 = !DILocation(line: 39, column: 83, scope: !175)
!191 = !DILocation(line: 39, column: 97, scope: !175)
!192 = !DILocation(line: 39, column: 101, scope: !175)
!193 = !DILocation(line: 39, column: 105, scope: !175)
!194 = !DILocation(line: 39, column: 81, scope: !175)
!195 = !DILocation(line: 39, column: 128, scope: !175)
!196 = !DILocation(line: 39, column: 130, scope: !175)
!197 = !DILocation(line: 39, column: 118, scope: !175)
!198 = !DILocation(line: 39, column: 132, scope: !175)
!199 = !DILocation(line: 39, column: 136, scope: !175)
!200 = !DILocation(line: 39, column: 140, scope: !175)
!201 = !DILocation(line: 39, column: 24, scope: !175)
!202 = !DILocation(line: 39, column: 152, scope: !175)
!203 = !DILocation(line: 0, scope: !175)
!204 = !DILocation(line: 39, column: 3, scope: !171)
!205 = !DILocation(line: 40, column: 9, scope: !175)
!206 = !DILocation(line: 40, column: 8, scope: !175)
!207 = !DILocation(line: 40, column: 11, scope: !175)
!208 = !DILocation(line: 40, column: 10, scope: !175)
!209 = !DILocation(line: 40, column: 5, scope: !175)
!210 = !DILocation(line: 40, column: 4, scope: !175)
!211 = !DILocation(line: 39, column: 158, scope: !175)
!212 = !DILocation(line: 39, column: 3, scope: !175)
!213 = distinct !{!213, !204, !214, !93}
!214 = !DILocation(line: 40, column: 11, scope: !171)
!215 = !DILocation(line: 41, column: 7, scope: !216)
!216 = distinct !DILexicalBlock(scope: !152, file: !8, line: 41, column: 7)
!217 = !DILocation(line: 41, column: 8, scope: !216)
!218 = !DILocation(line: 41, column: 13, scope: !216)
!219 = !DILocation(line: 42, column: 11, scope: !152)
!220 = !DILocation(line: 42, column: 6, scope: !152)
!221 = !DILocation(line: 42, column: 3, scope: !152)
!222 = !DILocation(line: 42, column: 9, scope: !152)
!223 = !DILocation(line: 43, column: 8, scope: !224)
!224 = distinct !DILexicalBlock(scope: !152, file: !8, line: 43, column: 7)
!225 = !DILocation(line: 43, column: 10, scope: !224)
!226 = !DILocation(line: 43, column: 13, scope: !224)
!227 = !DILocation(line: 43, column: 17, scope: !224)
!228 = !DILocation(line: 43, column: 20, scope: !224)
!229 = !DILocation(line: 43, column: 24, scope: !224)
!230 = !DILocation(line: 43, column: 27, scope: !224)
!231 = !DILocation(line: 43, column: 28, scope: !224)
!232 = !DILocation(line: 43, column: 34, scope: !224)
!233 = !DILocation(line: 44, column: 7, scope: !234)
!234 = distinct !DILexicalBlock(scope: !152, file: !8, line: 44, column: 7)
!235 = !DILocation(line: 44, column: 8, scope: !234)
!236 = !DILocation(line: 44, column: 13, scope: !234)
!237 = !DILocation(line: 45, column: 7, scope: !238)
!238 = distinct !DILexicalBlock(scope: !152, file: !8, line: 45, column: 7)
!239 = !DILocation(line: 45, column: 9, scope: !238)
!240 = !DILocation(line: 45, column: 11, scope: !238)
!241 = !DILocation(line: 46, column: 8, scope: !242)
!242 = distinct !DILexicalBlock(scope: !243, file: !8, line: 46, column: 8)
!243 = distinct !DILexicalBlock(scope: !238, file: !8, line: 45, column: 18)
!244 = !DILocation(line: 46, column: 10, scope: !242)
!245 = !DILocation(line: 46, column: 12, scope: !242)
!246 = !DILocation(line: 46, column: 18, scope: !242)
!247 = !DILocation(line: 46, column: 22, scope: !242)
!248 = !DILocation(line: 46, column: 23, scope: !242)
!249 = !DILocation(line: 46, column: 26, scope: !242)
!250 = !DILocation(line: 46, column: 29, scope: !242)
!251 = !DILocation(line: 46, column: 32, scope: !242)
!252 = !DILocation(line: 46, column: 37, scope: !242)
!253 = !DILocation(line: 47, column: 11, scope: !243)
!254 = !DILocation(line: 48, column: 5, scope: !243)
!255 = !DILocation(line: 49, column: 4, scope: !243)
!256 = !DILocation(line: 51, column: 8, scope: !152)
!257 = !DILocation(line: 51, column: 9, scope: !152)
!258 = !DILocation(line: 51, column: 5, scope: !152)
!259 = !DILocation(line: 52, column: 2, scope: !152)
!260 = !DILocation(line: 32, column: 15, scope: !153)
!261 = !DILocation(line: 32, column: 2, scope: !153)
!262 = distinct !{!262, !263, !264}
!263 = !DILocation(line: 32, column: 2, scope: !148)
!264 = !DILocation(line: 52, column: 2, scope: !148)
!265 = !DILocation(line: 53, column: 6, scope: !266)
!266 = distinct !DILexicalBlock(scope: !14, file: !8, line: 53, column: 6)
!267 = !DILocation(line: 53, column: 9, scope: !266)
!268 = !DILocation(line: 54, column: 10, scope: !269)
!269 = distinct !DILexicalBlock(scope: !270, file: !8, line: 54, column: 3)
!270 = distinct !DILexicalBlock(scope: !266, file: !8, line: 53, column: 14)
!271 = !DILocation(line: 54, column: 12, scope: !269)
!272 = !DILocation(line: 54, column: 11, scope: !269)
!273 = !DILocation(line: 54, column: 9, scope: !269)
!274 = !DILocation(line: 54, column: 8, scope: !269)
!275 = !DILocation(line: 54, column: 17, scope: !276)
!276 = distinct !DILexicalBlock(scope: !269, file: !8, line: 54, column: 3)
!277 = !DILocation(line: 54, column: 18, scope: !276)
!278 = !DILocation(line: 54, column: 3, scope: !269)
!279 = !DILocation(line: 54, column: 47, scope: !276)
!280 = !DILocation(line: 54, column: 51, scope: !276)
!281 = !DILocation(line: 54, column: 50, scope: !276)
!282 = !DILocation(line: 54, column: 44, scope: !276)
!283 = !DILocation(line: 54, column: 31, scope: !276)
!284 = !DILocation(line: 54, column: 34, scope: !276)
!285 = !DILocation(line: 54, column: 37, scope: !276)
!286 = !DILocation(line: 54, column: 36, scope: !276)
!287 = !DILocation(line: 54, column: 39, scope: !276)
!288 = !DILocation(line: 54, column: 38, scope: !276)
!289 = !DILocation(line: 54, column: 28, scope: !276)
!290 = !DILocation(line: 54, column: 42, scope: !276)
!291 = !DILocation(line: 54, column: 24, scope: !276)
!292 = !DILocation(line: 54, column: 3, scope: !276)
!293 = distinct !{!293, !278, !294, !93}
!294 = !DILocation(line: 54, column: 52, scope: !269)
!295 = !DILocation(line: 55, column: 9, scope: !296)
!296 = distinct !DILexicalBlock(scope: !270, file: !8, line: 55, column: 3)
!297 = !DILocation(line: 55, column: 8, scope: !296)
!298 = !DILocation(line: 55, column: 13, scope: !299)
!299 = distinct !DILexicalBlock(scope: !296, file: !8, line: 55, column: 3)
!300 = !DILocation(line: 55, column: 17, scope: !299)
!301 = !DILocation(line: 55, column: 16, scope: !299)
!302 = !DILocation(line: 55, column: 14, scope: !299)
!303 = !DILocation(line: 55, column: 3, scope: !296)
!304 = !DILocation(line: 55, column: 28, scope: !299)
!305 = !DILocation(line: 55, column: 32, scope: !299)
!306 = !DILocation(line: 55, column: 31, scope: !299)
!307 = !DILocation(line: 55, column: 25, scope: !299)
!308 = !DILocation(line: 55, column: 35, scope: !299)
!309 = !DILocation(line: 55, column: 21, scope: !299)
!310 = !DILocation(line: 55, column: 3, scope: !299)
!311 = distinct !{!311, !303, !312, !93}
!312 = !DILocation(line: 55, column: 37, scope: !296)
!313 = !DILocation(line: 56, column: 2, scope: !270)
!314 = !DILocation(line: 57, column: 8, scope: !315)
!315 = distinct !DILexicalBlock(scope: !14, file: !8, line: 57, column: 2)
!316 = !DILocation(line: 57, column: 7, scope: !315)
!317 = !DILocation(line: 57, column: 12, scope: !318)
!318 = distinct !DILexicalBlock(scope: !315, file: !8, line: 57, column: 2)
!319 = !DILocation(line: 57, column: 13, scope: !318)
!320 = !DILocation(line: 57, column: 2, scope: !315)
!321 = !DILocation(line: 58, column: 13, scope: !322)
!322 = distinct !DILexicalBlock(scope: !318, file: !8, line: 57, column: 22)
!323 = !DILocation(line: 58, column: 10, scope: !322)
!324 = !DILocation(line: 58, column: 15, scope: !322)
!325 = !DILocation(line: 58, column: 5, scope: !322)
!326 = !DILocation(line: 58, column: 8, scope: !322)
!327 = !DILocation(line: 59, column: 13, scope: !322)
!328 = !DILocation(line: 59, column: 10, scope: !322)
!329 = !DILocation(line: 59, column: 5, scope: !322)
!330 = !DILocation(line: 59, column: 8, scope: !322)
!331 = !DILocation(line: 60, column: 2, scope: !322)
!332 = !DILocation(line: 57, column: 18, scope: !318)
!333 = !DILocation(line: 57, column: 2, scope: !318)
!334 = distinct !{!334, !320, !335, !93}
!335 = !DILocation(line: 60, column: 2, scope: !315)
!336 = !DILocation(line: 61, column: 6, scope: !337)
!337 = distinct !DILexicalBlock(scope: !14, file: !8, line: 61, column: 6)
!338 = !DILocation(line: 61, column: 14, scope: !337)
!339 = !DILocation(line: 61, column: 44, scope: !337)
!340 = !DILocation(line: 61, column: 47, scope: !337)
!341 = !DILocation(line: 61, column: 48, scope: !337)
!342 = !DILocation(line: 61, column: 17, scope: !337)
!343 = !DILocation(line: 61, column: 52, scope: !337)
!344 = !DILocation(line: 61, column: 58, scope: !337)
!345 = !DILocation(line: 62, column: 2, scope: !14)
!346 = !DILocation(line: 63, column: 1, scope: !14)
