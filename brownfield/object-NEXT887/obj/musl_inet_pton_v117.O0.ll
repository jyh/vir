; ModuleID = 'musl_inet_pton_v117.c'
source_filename = "musl_inet_pton_v117.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @inet_pton(i32 noundef %af, ptr noalias noundef %s, ptr noalias noundef %a0) #0 !dbg !12 {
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
    #dbg_declare(ptr %af.addr, !22, !DIExpression(), !23)
  store ptr %s, ptr %s.addr, align 8
    #dbg_declare(ptr %s.addr, !24, !DIExpression(), !25)
  store ptr %a0, ptr %a0.addr, align 8
    #dbg_declare(ptr %a0.addr, !26, !DIExpression(), !27)
    #dbg_declare(ptr %ip, !28, !DIExpression(), !35)
    #dbg_declare(ptr %a, !36, !DIExpression(), !39)
  %0 = load ptr, ptr %a0.addr, align 8, !dbg !40
  store ptr %0, ptr %a, align 8, !dbg !39
    #dbg_declare(ptr %i, !41, !DIExpression(), !42)
    #dbg_declare(ptr %j, !43, !DIExpression(), !44)
    #dbg_declare(ptr %v, !45, !DIExpression(), !46)
    #dbg_declare(ptr %d, !47, !DIExpression(), !48)
    #dbg_declare(ptr %brk, !49, !DIExpression(), !50)
  store i32 -1, ptr %brk, align 4, !dbg !50
    #dbg_declare(ptr %need_v4, !51, !DIExpression(), !52)
  store i32 0, ptr %need_v4, align 4, !dbg !52
  %1 = load i32, ptr %af.addr, align 4, !dbg !53
  %cmp = icmp eq i32 %1, 2, !dbg !55
  br i1 %cmp, label %if.then, label %if.else, !dbg !55

if.then:                                          ; preds = %entry
  store i32 0, ptr %i, align 4, !dbg !56
  br label %for.cond, !dbg !59

for.cond:                                         ; preds = %for.inc41, %if.then
  %2 = load i32, ptr %i, align 4, !dbg !60
  %cmp1 = icmp slt i32 %2, 4, !dbg !62
  br i1 %cmp1, label %for.body, label %for.end43, !dbg !63

for.body:                                         ; preds = %for.cond
  store i32 0, ptr %j, align 4, !dbg !64
  store i32 0, ptr %v, align 4, !dbg !67
  br label %for.cond2, !dbg !68

for.cond2:                                        ; preds = %for.inc, %for.body
  %3 = load i32, ptr %j, align 4, !dbg !69
  %cmp3 = icmp slt i32 %3, 3, !dbg !71
  br i1 %cmp3, label %land.rhs, label %land.end, !dbg !72

land.rhs:                                         ; preds = %for.cond2
  %4 = load ptr, ptr %s.addr, align 8, !dbg !73
  %5 = load i32, ptr %j, align 4, !dbg !74
  %idxprom = sext i32 %5 to i64, !dbg !73
  %arrayidx = getelementptr inbounds i8, ptr %4, i64 %idxprom, !dbg !73
  %6 = load i8, ptr %arrayidx, align 1, !dbg !73
  %conv = sext i8 %6 to i32, !dbg !73
  %call = call i32 @isdigit(i32 noundef %conv) #5, !dbg !75
  %tobool = icmp ne i32 %call, 0, !dbg !72
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond2
  %7 = phi i1 [ false, %for.cond2 ], [ %tobool, %land.rhs ], !dbg !76
  br i1 %7, label %for.body4, label %for.end, !dbg !77

for.body4:                                        ; preds = %land.end
  %8 = load i32, ptr %v, align 4, !dbg !78
  %mul = mul nsw i32 10, %8, !dbg !79
  %9 = load ptr, ptr %s.addr, align 8, !dbg !80
  %10 = load i32, ptr %j, align 4, !dbg !81
  %idxprom5 = sext i32 %10 to i64, !dbg !80
  %arrayidx6 = getelementptr inbounds i8, ptr %9, i64 %idxprom5, !dbg !80
  %11 = load i8, ptr %arrayidx6, align 1, !dbg !80
  %conv7 = sext i8 %11 to i32, !dbg !80
  %add = add nsw i32 %mul, %conv7, !dbg !82
  %sub = sub nsw i32 %add, 48, !dbg !83
  store i32 %sub, ptr %v, align 4, !dbg !84
  br label %for.inc, !dbg !85

for.inc:                                          ; preds = %for.body4
  %12 = load i32, ptr %j, align 4, !dbg !86
  %inc = add nsw i32 %12, 1, !dbg !86
  store i32 %inc, ptr %j, align 4, !dbg !86
  br label %for.cond2, !dbg !87, !llvm.loop !88

for.end:                                          ; preds = %land.end
  %13 = load i32, ptr %j, align 4, !dbg !91
  %cmp8 = icmp eq i32 %13, 0, !dbg !93
  br i1 %cmp8, label %if.then19, label %lor.lhs.false, !dbg !94

lor.lhs.false:                                    ; preds = %for.end
  %14 = load i32, ptr %j, align 4, !dbg !95
  %cmp10 = icmp sgt i32 %14, 1, !dbg !96
  br i1 %cmp10, label %land.lhs.true, label %lor.lhs.false16, !dbg !97

land.lhs.true:                                    ; preds = %lor.lhs.false
  %15 = load ptr, ptr %s.addr, align 8, !dbg !98
  %arrayidx12 = getelementptr inbounds i8, ptr %15, i64 0, !dbg !98
  %16 = load i8, ptr %arrayidx12, align 1, !dbg !98
  %conv13 = sext i8 %16 to i32, !dbg !98
  %cmp14 = icmp eq i32 %conv13, 48, !dbg !99
  br i1 %cmp14, label %if.then19, label %lor.lhs.false16, !dbg !100

lor.lhs.false16:                                  ; preds = %land.lhs.true, %lor.lhs.false
  %17 = load i32, ptr %v, align 4, !dbg !101
  %cmp17 = icmp sgt i32 %17, 255, !dbg !102
  br i1 %cmp17, label %if.then19, label %if.end, !dbg !100

if.then19:                                        ; preds = %lor.lhs.false16, %land.lhs.true, %for.end
  store i32 0, ptr %retval, align 4, !dbg !103
  br label %return, !dbg !103

if.end:                                           ; preds = %lor.lhs.false16
  %18 = load i32, ptr %v, align 4, !dbg !104
  %conv20 = trunc i32 %18 to i8, !dbg !104
  %19 = load ptr, ptr %a, align 8, !dbg !105
  %20 = load i32, ptr %i, align 4, !dbg !106
  %idxprom21 = sext i32 %20 to i64, !dbg !105
  %arrayidx22 = getelementptr inbounds i8, ptr %19, i64 %idxprom21, !dbg !105
  store i8 %conv20, ptr %arrayidx22, align 1, !dbg !107
  %21 = load ptr, ptr %s.addr, align 8, !dbg !108
  %22 = load i32, ptr %j, align 4, !dbg !110
  %idxprom23 = sext i32 %22 to i64, !dbg !108
  %arrayidx24 = getelementptr inbounds i8, ptr %21, i64 %idxprom23, !dbg !108
  %23 = load i8, ptr %arrayidx24, align 1, !dbg !108
  %conv25 = sext i8 %23 to i32, !dbg !108
  %cmp26 = icmp eq i32 %conv25, 0, !dbg !111
  br i1 %cmp26, label %land.lhs.true28, label %if.end32, !dbg !112

land.lhs.true28:                                  ; preds = %if.end
  %24 = load i32, ptr %i, align 4, !dbg !113
  %cmp29 = icmp eq i32 %24, 3, !dbg !114
  br i1 %cmp29, label %if.then31, label %if.end32, !dbg !112

if.then31:                                        ; preds = %land.lhs.true28
  store i32 1, ptr %retval, align 4, !dbg !115
  br label %return, !dbg !115

if.end32:                                         ; preds = %land.lhs.true28, %if.end
  %25 = load ptr, ptr %s.addr, align 8, !dbg !116
  %26 = load i32, ptr %j, align 4, !dbg !118
  %idxprom33 = sext i32 %26 to i64, !dbg !116
  %arrayidx34 = getelementptr inbounds i8, ptr %25, i64 %idxprom33, !dbg !116
  %27 = load i8, ptr %arrayidx34, align 1, !dbg !116
  %conv35 = sext i8 %27 to i32, !dbg !116
  %cmp36 = icmp ne i32 %conv35, 46, !dbg !119
  br i1 %cmp36, label %if.then38, label %if.end39, !dbg !119

if.then38:                                        ; preds = %if.end32
  store i32 0, ptr %retval, align 4, !dbg !120
  br label %return, !dbg !120

if.end39:                                         ; preds = %if.end32
  %28 = load i32, ptr %j, align 4, !dbg !121
  %add40 = add nsw i32 %28, 1, !dbg !122
  %29 = load ptr, ptr %s.addr, align 8, !dbg !123
  %idx.ext = sext i32 %add40 to i64, !dbg !123
  %add.ptr = getelementptr inbounds i8, ptr %29, i64 %idx.ext, !dbg !123
  store ptr %add.ptr, ptr %s.addr, align 8, !dbg !123
  br label %for.inc41, !dbg !124

for.inc41:                                        ; preds = %if.end39
  %30 = load i32, ptr %i, align 4, !dbg !125
  %inc42 = add nsw i32 %30, 1, !dbg !125
  store i32 %inc42, ptr %i, align 4, !dbg !125
  br label %for.cond, !dbg !126, !llvm.loop !127

for.end43:                                        ; preds = %for.cond
  store i32 0, ptr %retval, align 4, !dbg !129
  br label %return, !dbg !129

if.else:                                          ; preds = %entry
  %31 = load i32, ptr %af.addr, align 4, !dbg !130
  %cmp44 = icmp ne i32 %31, 30, !dbg !132
  br i1 %cmp44, label %if.then46, label %if.end48, !dbg !132

if.then46:                                        ; preds = %if.else
  %call47 = call ptr @__error(), !dbg !133
  store i32 47, ptr %call47, align 4, !dbg !135
  store i32 -1, ptr %retval, align 4, !dbg !136
  br label %return, !dbg !136

if.end48:                                         ; preds = %if.else
  br label %if.end49

if.end49:                                         ; preds = %if.end48
  %32 = load ptr, ptr %s.addr, align 8, !dbg !137
  %33 = load i8, ptr %32, align 1, !dbg !139
  %conv50 = sext i8 %33 to i32, !dbg !139
  %cmp51 = icmp eq i32 %conv50, 58, !dbg !140
  br i1 %cmp51, label %land.lhs.true53, label %if.end58, !dbg !141

land.lhs.true53:                                  ; preds = %if.end49
  %34 = load ptr, ptr %s.addr, align 8, !dbg !142
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %34, i32 1, !dbg !142
  store ptr %incdec.ptr, ptr %s.addr, align 8, !dbg !142
  %35 = load i8, ptr %incdec.ptr, align 1, !dbg !143
  %conv54 = sext i8 %35 to i32, !dbg !143
  %cmp55 = icmp ne i32 %conv54, 58, !dbg !144
  br i1 %cmp55, label %if.then57, label %if.end58, !dbg !141

if.then57:                                        ; preds = %land.lhs.true53
  store i32 0, ptr %retval, align 4, !dbg !145
  br label %return, !dbg !145

if.end58:                                         ; preds = %land.lhs.true53, %if.end49
  store i32 0, ptr %i, align 4, !dbg !146
  br label %for.cond59, !dbg !148

for.cond59:                                       ; preds = %for.inc138, %if.end58
  %36 = load ptr, ptr %s.addr, align 8, !dbg !149
  %arrayidx60 = getelementptr inbounds i8, ptr %36, i64 0, !dbg !149
  %37 = load i8, ptr %arrayidx60, align 1, !dbg !149
  %conv61 = sext i8 %37 to i32, !dbg !149
  %cmp62 = icmp eq i32 %conv61, 58, !dbg !153
  br i1 %cmp62, label %land.lhs.true64, label %if.end74, !dbg !154

land.lhs.true64:                                  ; preds = %for.cond59
  %38 = load i32, ptr %brk, align 4, !dbg !155
  %cmp65 = icmp slt i32 %38, 0, !dbg !156
  br i1 %cmp65, label %if.then67, label %if.end74, !dbg !154

if.then67:                                        ; preds = %land.lhs.true64
  %39 = load i32, ptr %i, align 4, !dbg !157
  store i32 %39, ptr %brk, align 4, !dbg !159
  %40 = load i32, ptr %i, align 4, !dbg !160
  %idxprom68 = sext i32 %40 to i64, !dbg !161
  %arrayidx69 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom68, !dbg !161
  store i16 0, ptr %arrayidx69, align 2, !dbg !162
  %41 = load ptr, ptr %s.addr, align 8, !dbg !163
  %incdec.ptr70 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !163
  store ptr %incdec.ptr70, ptr %s.addr, align 8, !dbg !163
  %42 = load i8, ptr %incdec.ptr70, align 1, !dbg !165
  %tobool71 = icmp ne i8 %42, 0, !dbg !165
  br i1 %tobool71, label %if.end73, label %if.then72, !dbg !166

if.then72:                                        ; preds = %if.then67
  br label %for.end140, !dbg !167

if.end73:                                         ; preds = %if.then67
  br label %for.inc138, !dbg !168

if.end74:                                         ; preds = %land.lhs.true64, %for.cond59
  store i32 0, ptr %j, align 4, !dbg !169
  store i32 0, ptr %v, align 4, !dbg !171
  br label %for.cond75, !dbg !172

for.cond75:                                       ; preds = %for.inc89, %if.end74
  %43 = load i32, ptr %j, align 4, !dbg !173
  %cmp76 = icmp slt i32 %43, 4, !dbg !175
  br i1 %cmp76, label %land.rhs78, label %land.end85, !dbg !176

land.rhs78:                                       ; preds = %for.cond75
  %44 = load ptr, ptr %s.addr, align 8, !dbg !177
  %45 = load i32, ptr %j, align 4, !dbg !178
  %idxprom79 = sext i32 %45 to i64, !dbg !177
  %arrayidx80 = getelementptr inbounds i8, ptr %44, i64 %idxprom79, !dbg !177
  %46 = load i8, ptr %arrayidx80, align 1, !dbg !177
  %conv81 = sext i8 %46 to i32, !dbg !177
  %call82 = call i32 @hexval(i32 noundef %conv81), !dbg !179
  store i32 %call82, ptr %d, align 4, !dbg !180
  %cmp83 = icmp sge i32 %call82, 0, !dbg !181
  br label %land.end85

land.end85:                                       ; preds = %land.rhs78, %for.cond75
  %47 = phi i1 [ false, %for.cond75 ], [ %cmp83, %land.rhs78 ], !dbg !182
  br i1 %47, label %for.body86, label %for.end91, !dbg !183

for.body86:                                       ; preds = %land.end85
  %48 = load i32, ptr %v, align 4, !dbg !184
  %mul87 = mul nsw i32 16, %48, !dbg !185
  %49 = load i32, ptr %d, align 4, !dbg !186
  %add88 = add nsw i32 %mul87, %49, !dbg !187
  store i32 %add88, ptr %v, align 4, !dbg !188
  br label %for.inc89, !dbg !189

for.inc89:                                        ; preds = %for.body86
  %50 = load i32, ptr %j, align 4, !dbg !190
  %inc90 = add nsw i32 %50, 1, !dbg !190
  store i32 %inc90, ptr %j, align 4, !dbg !190
  br label %for.cond75, !dbg !191, !llvm.loop !192

for.end91:                                        ; preds = %land.end85
  %51 = load i32, ptr %j, align 4, !dbg !194
  %cmp92 = icmp eq i32 %51, 0, !dbg !196
  br i1 %cmp92, label %if.then94, label %if.end95, !dbg !196

if.then94:                                        ; preds = %for.end91
  store i32 0, ptr %retval, align 4, !dbg !197
  br label %return, !dbg !197

if.end95:                                         ; preds = %for.end91
  %52 = load i32, ptr %v, align 4, !dbg !198
  %conv96 = trunc i32 %52 to i16, !dbg !198
  %53 = load i32, ptr %i, align 4, !dbg !199
  %idxprom97 = sext i32 %53 to i64, !dbg !200
  %arrayidx98 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom97, !dbg !200
  store i16 %conv96, ptr %arrayidx98, align 2, !dbg !201
  %54 = load ptr, ptr %s.addr, align 8, !dbg !202
  %55 = load i32, ptr %j, align 4, !dbg !204
  %idxprom99 = sext i32 %55 to i64, !dbg !202
  %arrayidx100 = getelementptr inbounds i8, ptr %54, i64 %idxprom99, !dbg !202
  %56 = load i8, ptr %arrayidx100, align 1, !dbg !202
  %tobool101 = icmp ne i8 %56, 0, !dbg !202
  br i1 %tobool101, label %if.end109, label %land.lhs.true102, !dbg !205

land.lhs.true102:                                 ; preds = %if.end95
  %57 = load i32, ptr %brk, align 4, !dbg !206
  %cmp103 = icmp sge i32 %57, 0, !dbg !207
  br i1 %cmp103, label %if.then108, label %lor.lhs.false105, !dbg !208

lor.lhs.false105:                                 ; preds = %land.lhs.true102
  %58 = load i32, ptr %i, align 4, !dbg !209
  %cmp106 = icmp eq i32 %58, 7, !dbg !210
  br i1 %cmp106, label %if.then108, label %if.end109, !dbg !205

if.then108:                                       ; preds = %lor.lhs.false105, %land.lhs.true102
  br label %for.end140, !dbg !211

if.end109:                                        ; preds = %lor.lhs.false105, %if.end95
  %59 = load i32, ptr %i, align 4, !dbg !212
  %cmp110 = icmp eq i32 %59, 7, !dbg !214
  br i1 %cmp110, label %if.then112, label %if.end113, !dbg !214

if.then112:                                       ; preds = %if.end109
  store i32 0, ptr %retval, align 4, !dbg !215
  br label %return, !dbg !215

if.end113:                                        ; preds = %if.end109
  %60 = load ptr, ptr %s.addr, align 8, !dbg !216
  %61 = load i32, ptr %j, align 4, !dbg !218
  %idxprom114 = sext i32 %61 to i64, !dbg !216
  %arrayidx115 = getelementptr inbounds i8, ptr %60, i64 %idxprom114, !dbg !216
  %62 = load i8, ptr %arrayidx115, align 1, !dbg !216
  %conv116 = sext i8 %62 to i32, !dbg !216
  %cmp117 = icmp ne i32 %conv116, 58, !dbg !219
  br i1 %cmp117, label %if.then119, label %if.end134, !dbg !219

if.then119:                                       ; preds = %if.end113
  %63 = load ptr, ptr %s.addr, align 8, !dbg !220
  %64 = load i32, ptr %j, align 4, !dbg !223
  %idxprom120 = sext i32 %64 to i64, !dbg !220
  %arrayidx121 = getelementptr inbounds i8, ptr %63, i64 %idxprom120, !dbg !220
  %65 = load i8, ptr %arrayidx121, align 1, !dbg !220
  %conv122 = sext i8 %65 to i32, !dbg !220
  %cmp123 = icmp ne i32 %conv122, 46, !dbg !224
  br i1 %cmp123, label %if.then131, label %lor.lhs.false125, !dbg !225

lor.lhs.false125:                                 ; preds = %if.then119
  %66 = load i32, ptr %i, align 4, !dbg !226
  %cmp126 = icmp slt i32 %66, 6, !dbg !227
  br i1 %cmp126, label %land.lhs.true128, label %if.end132, !dbg !228

land.lhs.true128:                                 ; preds = %lor.lhs.false125
  %67 = load i32, ptr %brk, align 4, !dbg !229
  %cmp129 = icmp slt i32 %67, 0, !dbg !230
  br i1 %cmp129, label %if.then131, label %if.end132, !dbg !225

if.then131:                                       ; preds = %land.lhs.true128, %if.then119
  store i32 0, ptr %retval, align 4, !dbg !231
  br label %return, !dbg !231

if.end132:                                        ; preds = %land.lhs.true128, %lor.lhs.false125
  store i32 1, ptr %need_v4, align 4, !dbg !232
  %68 = load i32, ptr %i, align 4, !dbg !233
  %inc133 = add nsw i32 %68, 1, !dbg !233
  store i32 %inc133, ptr %i, align 4, !dbg !233
  br label %for.end140, !dbg !234

if.end134:                                        ; preds = %if.end113
  %69 = load i32, ptr %j, align 4, !dbg !235
  %add135 = add nsw i32 %69, 1, !dbg !236
  %70 = load ptr, ptr %s.addr, align 8, !dbg !237
  %idx.ext136 = sext i32 %add135 to i64, !dbg !237
  %add.ptr137 = getelementptr inbounds i8, ptr %70, i64 %idx.ext136, !dbg !237
  store ptr %add.ptr137, ptr %s.addr, align 8, !dbg !237
  br label %for.inc138, !dbg !238

for.inc138:                                       ; preds = %if.end134, %if.end73
  %71 = load i32, ptr %i, align 4, !dbg !239
  %inc139 = add nsw i32 %71, 1, !dbg !239
  store i32 %inc139, ptr %i, align 4, !dbg !239
  br label %for.cond59, !dbg !240, !llvm.loop !241

for.end140:                                       ; preds = %if.end132, %if.then108, %if.then72
  %72 = load i32, ptr %brk, align 4, !dbg !244
  %cmp141 = icmp sge i32 %72, 0, !dbg !246
  br i1 %cmp141, label %if.then143, label %if.end175, !dbg !246

if.then143:                                       ; preds = %for.end140
  %arraydecay = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !247
  %73 = load i32, ptr %brk, align 4, !dbg !247
  %idx.ext144 = sext i32 %73 to i64, !dbg !247
  %add.ptr145 = getelementptr inbounds i16, ptr %arraydecay, i64 %idx.ext144, !dbg !247
  %add.ptr146 = getelementptr inbounds i16, ptr %add.ptr145, i64 7, !dbg !247
  %74 = load i32, ptr %i, align 4, !dbg !247
  %idx.ext147 = sext i32 %74 to i64, !dbg !247
  %idx.neg = sub i64 0, %idx.ext147, !dbg !247
  %add.ptr148 = getelementptr inbounds i16, ptr %add.ptr146, i64 %idx.neg, !dbg !247
  %arraydecay149 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !247
  %75 = load i32, ptr %brk, align 4, !dbg !247
  %idx.ext150 = sext i32 %75 to i64, !dbg !247
  %add.ptr151 = getelementptr inbounds i16, ptr %arraydecay149, i64 %idx.ext150, !dbg !247
  %76 = load i32, ptr %i, align 4, !dbg !247
  %add152 = add nsw i32 %76, 1, !dbg !247
  %77 = load i32, ptr %brk, align 4, !dbg !247
  %sub153 = sub nsw i32 %add152, %77, !dbg !247
  %mul154 = mul nsw i32 2, %sub153, !dbg !247
  %conv155 = sext i32 %mul154 to i64, !dbg !247
  %arraydecay156 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !247
  %78 = load i32, ptr %brk, align 4, !dbg !247
  %idx.ext157 = sext i32 %78 to i64, !dbg !247
  %add.ptr158 = getelementptr inbounds i16, ptr %arraydecay156, i64 %idx.ext157, !dbg !247
  %add.ptr159 = getelementptr inbounds i16, ptr %add.ptr158, i64 7, !dbg !247
  %79 = load i32, ptr %i, align 4, !dbg !247
  %idx.ext160 = sext i32 %79 to i64, !dbg !247
  %idx.neg161 = sub i64 0, %idx.ext160, !dbg !247
  %add.ptr162 = getelementptr inbounds i16, ptr %add.ptr159, i64 %idx.neg161, !dbg !247
  %80 = call i64 @llvm.objectsize.i64.p0(ptr %add.ptr162, i1 false, i1 true, i1 false), !dbg !247
  %call163 = call ptr @__memmove_chk(ptr noundef %add.ptr148, ptr noundef %add.ptr151, i64 noundef %conv155, i64 noundef %80) #6, !dbg !247
  store i32 0, ptr %j, align 4, !dbg !249
  br label %for.cond164, !dbg !251

for.cond164:                                      ; preds = %for.inc172, %if.then143
  %81 = load i32, ptr %j, align 4, !dbg !252
  %82 = load i32, ptr %i, align 4, !dbg !254
  %sub165 = sub nsw i32 7, %82, !dbg !255
  %cmp166 = icmp slt i32 %81, %sub165, !dbg !256
  br i1 %cmp166, label %for.body168, label %for.end174, !dbg !257

for.body168:                                      ; preds = %for.cond164
  %83 = load i32, ptr %brk, align 4, !dbg !258
  %84 = load i32, ptr %j, align 4, !dbg !259
  %add169 = add nsw i32 %83, %84, !dbg !260
  %idxprom170 = sext i32 %add169 to i64, !dbg !261
  %arrayidx171 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom170, !dbg !261
  store i16 0, ptr %arrayidx171, align 2, !dbg !262
  br label %for.inc172, !dbg !261

for.inc172:                                       ; preds = %for.body168
  %85 = load i32, ptr %j, align 4, !dbg !263
  %inc173 = add nsw i32 %85, 1, !dbg !263
  store i32 %inc173, ptr %j, align 4, !dbg !263
  br label %for.cond164, !dbg !264, !llvm.loop !265

for.end174:                                       ; preds = %for.cond164
  br label %if.end175, !dbg !267

if.end175:                                        ; preds = %for.end174, %for.end140
  store i32 0, ptr %j, align 4, !dbg !268
  br label %for.cond176, !dbg !270

for.cond176:                                      ; preds = %for.inc189, %if.end175
  %86 = load i32, ptr %j, align 4, !dbg !271
  %cmp177 = icmp slt i32 %86, 8, !dbg !273
  br i1 %cmp177, label %for.body179, label %for.end191, !dbg !274

for.body179:                                      ; preds = %for.cond176
  %87 = load i32, ptr %j, align 4, !dbg !275
  %idxprom180 = sext i32 %87 to i64, !dbg !277
  %arrayidx181 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom180, !dbg !277
  %88 = load i16, ptr %arrayidx181, align 2, !dbg !277
  %conv182 = zext i16 %88 to i32, !dbg !277
  %shr = ashr i32 %conv182, 8, !dbg !278
  %conv183 = trunc i32 %shr to i8, !dbg !277
  %89 = load ptr, ptr %a, align 8, !dbg !279
  %incdec.ptr184 = getelementptr inbounds nuw i8, ptr %89, i32 1, !dbg !279
  store ptr %incdec.ptr184, ptr %a, align 8, !dbg !279
  store i8 %conv183, ptr %89, align 1, !dbg !280
  %90 = load i32, ptr %j, align 4, !dbg !281
  %idxprom185 = sext i32 %90 to i64, !dbg !282
  %arrayidx186 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom185, !dbg !282
  %91 = load i16, ptr %arrayidx186, align 2, !dbg !282
  %conv187 = trunc i16 %91 to i8, !dbg !282
  %92 = load ptr, ptr %a, align 8, !dbg !283
  %incdec.ptr188 = getelementptr inbounds nuw i8, ptr %92, i32 1, !dbg !283
  store ptr %incdec.ptr188, ptr %a, align 8, !dbg !283
  store i8 %conv187, ptr %92, align 1, !dbg !284
  br label %for.inc189, !dbg !285

for.inc189:                                       ; preds = %for.body179
  %93 = load i32, ptr %j, align 4, !dbg !286
  %inc190 = add nsw i32 %93, 1, !dbg !286
  store i32 %inc190, ptr %j, align 4, !dbg !286
  br label %for.cond176, !dbg !287, !llvm.loop !288

for.end191:                                       ; preds = %for.cond176
  %94 = load i32, ptr %need_v4, align 4, !dbg !290
  %tobool192 = icmp ne i32 %94, 0, !dbg !290
  br i1 %tobool192, label %land.lhs.true193, label %if.end199, !dbg !292

land.lhs.true193:                                 ; preds = %for.end191
  %95 = load ptr, ptr %s.addr, align 8, !dbg !293
  %96 = load ptr, ptr %a, align 8, !dbg !294
  %add.ptr194 = getelementptr inbounds i8, ptr %96, i64 -4, !dbg !295
  %call195 = call i32 @inet_pton(i32 noundef 2, ptr noundef %95, ptr noundef %add.ptr194), !dbg !296
  %cmp196 = icmp sle i32 %call195, 0, !dbg !297
  br i1 %cmp196, label %if.then198, label %if.end199, !dbg !292

if.then198:                                       ; preds = %land.lhs.true193
  store i32 0, ptr %retval, align 4, !dbg !298
  br label %return, !dbg !298

if.end199:                                        ; preds = %land.lhs.true193, %for.end191
  store i32 1, ptr %retval, align 4, !dbg !299
  br label %return, !dbg !299

return:                                           ; preds = %if.end199, %if.then198, %if.then131, %if.then112, %if.then94, %if.then57, %if.then46, %for.end43, %if.then38, %if.then31, %if.then19
  %97 = load i32, ptr %retval, align 4, !dbg !300
  ret i32 %97, !dbg !300
}

; Function Attrs: nounwind willreturn memory(read)
declare i32 @isdigit(i32 noundef) #1

declare ptr @__error() #2

; Function Attrs: noinline nounwind ssp uwtable(sync)
define internal i32 @hexval(i32 noundef %c) #0 !dbg !301 {
entry:
  %retval = alloca i32, align 4
  %c.addr = alloca i32, align 4
  store i32 %c, ptr %c.addr, align 4
    #dbg_declare(ptr %c.addr, !305, !DIExpression(), !306)
  %0 = load i32, ptr %c.addr, align 4, !dbg !307
  %sub = sub i32 %0, 48, !dbg !309
  %cmp = icmp ult i32 %sub, 10, !dbg !310
  br i1 %cmp, label %if.then, label %if.end, !dbg !310

if.then:                                          ; preds = %entry
  %1 = load i32, ptr %c.addr, align 4, !dbg !311
  %sub1 = sub i32 %1, 48, !dbg !312
  store i32 %sub1, ptr %retval, align 4, !dbg !313
  br label %return, !dbg !313

if.end:                                           ; preds = %entry
  %2 = load i32, ptr %c.addr, align 4, !dbg !314
  %or = or i32 %2, 32, !dbg !314
  store i32 %or, ptr %c.addr, align 4, !dbg !314
  %3 = load i32, ptr %c.addr, align 4, !dbg !315
  %sub2 = sub i32 %3, 97, !dbg !317
  %cmp3 = icmp ult i32 %sub2, 6, !dbg !318
  br i1 %cmp3, label %if.then4, label %if.end6, !dbg !318

if.then4:                                         ; preds = %if.end
  %4 = load i32, ptr %c.addr, align 4, !dbg !319
  %sub5 = sub i32 %4, 97, !dbg !320
  %add = add i32 %sub5, 10, !dbg !321
  store i32 %add, ptr %retval, align 4, !dbg !322
  br label %return, !dbg !322

if.end6:                                          ; preds = %if.end
  store i32 -1, ptr %retval, align 4, !dbg !323
  br label %return, !dbg !323

return:                                           ; preds = %if.end6, %if.then4, %if.then
  %5 = load i32, ptr %retval, align 4, !dbg !324
  ret i32 %5, !dbg !324
}

; Function Attrs: nounwind
declare ptr @__memmove_chk(ptr noundef, ptr noundef, i64 noundef, i64 noundef) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.objectsize.i64.p0(ptr, i1 immarg, i1 immarg, i1 immarg) #4

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { nounwind willreturn memory(read) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { nounwind "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #4 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #5 = { nounwind willreturn memory(read) }
attributes #6 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!11}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "musl_inet_pton_v117.c", directory: ".", checksumkind: CSK_MD5, checksum: "b67ff6edbceb5d1c4cfc692e9b71dd95")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!11 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!12 = distinct !DISubprogram(name: "inet_pton", scope: !8, file: !8, line: 15, type: !13, scopeLine: 16, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !21)
!13 = !DISubroutineType(types: !14)
!14 = !{!15, !15, !16, !20}
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !DIDerivedType(tag: DW_TAG_restrict_type, baseType: !17)
!17 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !18, size: 64)
!18 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !19)
!19 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!20 = !DIDerivedType(tag: DW_TAG_restrict_type, baseType: !10)
!21 = !{}
!22 = !DILocalVariable(name: "af", arg: 1, scope: !12, file: !8, line: 15, type: !15)
!23 = !DILocation(line: 15, column: 19, scope: !12)
!24 = !DILocalVariable(name: "s", arg: 2, scope: !12, file: !8, line: 15, type: !16)
!25 = !DILocation(line: 15, column: 44, scope: !12)
!26 = !DILocalVariable(name: "a0", arg: 3, scope: !12, file: !8, line: 15, type: !20)
!27 = !DILocation(line: 15, column: 62, scope: !12)
!28 = !DILocalVariable(name: "ip", scope: !12, file: !8, line: 17, type: !29)
!29 = !DICompositeType(tag: DW_TAG_array_type, baseType: !30, size: 128, elements: !33)
!30 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint16_t", file: !31, line: 31, baseType: !32)
!31 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint16_t.h", directory: "", checksumkind: CSK_MD5, checksum: "f0aa926da906b10566dd3171bf347ab7")
!32 = !DIBasicType(name: "unsigned short", size: 16, encoding: DW_ATE_unsigned)
!33 = !{!34}
!34 = !DISubrange(count: 8)
!35 = !DILocation(line: 17, column: 11, scope: !12)
!36 = !DILocalVariable(name: "a", scope: !12, file: !8, line: 18, type: !37)
!37 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !38, size: 64)
!38 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!39 = !DILocation(line: 18, column: 17, scope: !12)
!40 = !DILocation(line: 18, column: 21, scope: !12)
!41 = !DILocalVariable(name: "i", scope: !12, file: !8, line: 19, type: !15)
!42 = !DILocation(line: 19, column: 6, scope: !12)
!43 = !DILocalVariable(name: "j", scope: !12, file: !8, line: 19, type: !15)
!44 = !DILocation(line: 19, column: 9, scope: !12)
!45 = !DILocalVariable(name: "v", scope: !12, file: !8, line: 19, type: !15)
!46 = !DILocation(line: 19, column: 12, scope: !12)
!47 = !DILocalVariable(name: "d", scope: !12, file: !8, line: 19, type: !15)
!48 = !DILocation(line: 19, column: 15, scope: !12)
!49 = !DILocalVariable(name: "brk", scope: !12, file: !8, line: 19, type: !15)
!50 = !DILocation(line: 19, column: 18, scope: !12)
!51 = !DILocalVariable(name: "need_v4", scope: !12, file: !8, line: 19, type: !15)
!52 = !DILocation(line: 19, column: 26, scope: !12)
!53 = !DILocation(line: 21, column: 6, scope: !54)
!54 = distinct !DILexicalBlock(scope: !12, file: !8, line: 21, column: 6)
!55 = !DILocation(line: 21, column: 8, scope: !54)
!56 = !DILocation(line: 22, column: 9, scope: !57)
!57 = distinct !DILexicalBlock(scope: !58, file: !8, line: 22, column: 3)
!58 = distinct !DILexicalBlock(scope: !54, file: !8, line: 21, column: 19)
!59 = !DILocation(line: 22, column: 8, scope: !57)
!60 = !DILocation(line: 22, column: 13, scope: !61)
!61 = distinct !DILexicalBlock(scope: !57, file: !8, line: 22, column: 3)
!62 = !DILocation(line: 22, column: 14, scope: !61)
!63 = !DILocation(line: 22, column: 3, scope: !57)
!64 = !DILocation(line: 23, column: 12, scope: !65)
!65 = distinct !DILexicalBlock(scope: !66, file: !8, line: 23, column: 4)
!66 = distinct !DILexicalBlock(scope: !61, file: !8, line: 22, column: 23)
!67 = !DILocation(line: 23, column: 10, scope: !65)
!68 = !DILocation(line: 23, column: 9, scope: !65)
!69 = !DILocation(line: 23, column: 16, scope: !70)
!70 = distinct !DILexicalBlock(scope: !65, file: !8, line: 23, column: 4)
!71 = !DILocation(line: 23, column: 17, scope: !70)
!72 = !DILocation(line: 23, column: 20, scope: !70)
!73 = !DILocation(line: 23, column: 31, scope: !70)
!74 = !DILocation(line: 23, column: 33, scope: !70)
!75 = !DILocation(line: 23, column: 23, scope: !70)
!76 = !DILocation(line: 0, scope: !70)
!77 = !DILocation(line: 23, column: 4, scope: !65)
!78 = !DILocation(line: 24, column: 12, scope: !70)
!79 = !DILocation(line: 24, column: 11, scope: !70)
!80 = !DILocation(line: 24, column: 16, scope: !70)
!81 = !DILocation(line: 24, column: 18, scope: !70)
!82 = !DILocation(line: 24, column: 14, scope: !70)
!83 = !DILocation(line: 24, column: 20, scope: !70)
!84 = !DILocation(line: 24, column: 7, scope: !70)
!85 = !DILocation(line: 24, column: 5, scope: !70)
!86 = !DILocation(line: 23, column: 39, scope: !70)
!87 = !DILocation(line: 23, column: 4, scope: !70)
!88 = distinct !{!88, !77, !89, !90}
!89 = !DILocation(line: 24, column: 21, scope: !65)
!90 = !{!"llvm.loop.mustprogress"}
!91 = !DILocation(line: 25, column: 8, scope: !92)
!92 = distinct !DILexicalBlock(scope: !66, file: !8, line: 25, column: 8)
!93 = !DILocation(line: 25, column: 9, scope: !92)
!94 = !DILocation(line: 25, column: 13, scope: !92)
!95 = !DILocation(line: 25, column: 17, scope: !92)
!96 = !DILocation(line: 25, column: 18, scope: !92)
!97 = !DILocation(line: 25, column: 21, scope: !92)
!98 = !DILocation(line: 25, column: 24, scope: !92)
!99 = !DILocation(line: 25, column: 28, scope: !92)
!100 = !DILocation(line: 25, column: 35, scope: !92)
!101 = !DILocation(line: 25, column: 38, scope: !92)
!102 = !DILocation(line: 25, column: 39, scope: !92)
!103 = !DILocation(line: 25, column: 45, scope: !92)
!104 = !DILocation(line: 26, column: 11, scope: !66)
!105 = !DILocation(line: 26, column: 4, scope: !66)
!106 = !DILocation(line: 26, column: 6, scope: !66)
!107 = !DILocation(line: 26, column: 9, scope: !66)
!108 = !DILocation(line: 27, column: 8, scope: !109)
!109 = distinct !DILexicalBlock(scope: !66, file: !8, line: 27, column: 8)
!110 = !DILocation(line: 27, column: 10, scope: !109)
!111 = !DILocation(line: 27, column: 12, scope: !109)
!112 = !DILocation(line: 27, column: 16, scope: !109)
!113 = !DILocation(line: 27, column: 19, scope: !109)
!114 = !DILocation(line: 27, column: 20, scope: !109)
!115 = !DILocation(line: 27, column: 25, scope: !109)
!116 = !DILocation(line: 28, column: 8, scope: !117)
!117 = distinct !DILexicalBlock(scope: !66, file: !8, line: 28, column: 8)
!118 = !DILocation(line: 28, column: 10, scope: !117)
!119 = !DILocation(line: 28, column: 12, scope: !117)
!120 = !DILocation(line: 28, column: 19, scope: !117)
!121 = !DILocation(line: 29, column: 9, scope: !66)
!122 = !DILocation(line: 29, column: 10, scope: !66)
!123 = !DILocation(line: 29, column: 6, scope: !66)
!124 = !DILocation(line: 30, column: 3, scope: !66)
!125 = !DILocation(line: 22, column: 19, scope: !61)
!126 = !DILocation(line: 22, column: 3, scope: !61)
!127 = distinct !{!127, !63, !128, !90}
!128 = !DILocation(line: 30, column: 3, scope: !57)
!129 = !DILocation(line: 31, column: 3, scope: !58)
!130 = !DILocation(line: 32, column: 13, scope: !131)
!131 = distinct !DILexicalBlock(scope: !54, file: !8, line: 32, column: 13)
!132 = !DILocation(line: 32, column: 15, scope: !131)
!133 = !DILocation(line: 33, column: 3, scope: !134)
!134 = distinct !DILexicalBlock(scope: !131, file: !8, line: 32, column: 27)
!135 = !DILocation(line: 33, column: 9, scope: !134)
!136 = !DILocation(line: 34, column: 3, scope: !134)
!137 = !DILocation(line: 37, column: 7, scope: !138)
!138 = distinct !DILexicalBlock(scope: !12, file: !8, line: 37, column: 6)
!139 = !DILocation(line: 37, column: 6, scope: !138)
!140 = !DILocation(line: 37, column: 8, scope: !138)
!141 = !DILocation(line: 37, column: 14, scope: !138)
!142 = !DILocation(line: 37, column: 18, scope: !138)
!143 = !DILocation(line: 37, column: 17, scope: !138)
!144 = !DILocation(line: 37, column: 21, scope: !138)
!145 = !DILocation(line: 37, column: 28, scope: !138)
!146 = !DILocation(line: 39, column: 8, scope: !147)
!147 = distinct !DILexicalBlock(scope: !12, file: !8, line: 39, column: 2)
!148 = !DILocation(line: 39, column: 7, scope: !147)
!149 = !DILocation(line: 40, column: 7, scope: !150)
!150 = distinct !DILexicalBlock(scope: !151, file: !8, line: 40, column: 7)
!151 = distinct !DILexicalBlock(scope: !152, file: !8, line: 39, column: 19)
!152 = distinct !DILexicalBlock(scope: !147, file: !8, line: 39, column: 2)
!153 = !DILocation(line: 40, column: 11, scope: !150)
!154 = !DILocation(line: 40, column: 17, scope: !150)
!155 = !DILocation(line: 40, column: 20, scope: !150)
!156 = !DILocation(line: 40, column: 23, scope: !150)
!157 = !DILocation(line: 41, column: 8, scope: !158)
!158 = distinct !DILexicalBlock(scope: !150, file: !8, line: 40, column: 27)
!159 = !DILocation(line: 41, column: 7, scope: !158)
!160 = !DILocation(line: 42, column: 7, scope: !158)
!161 = !DILocation(line: 42, column: 4, scope: !158)
!162 = !DILocation(line: 42, column: 9, scope: !158)
!163 = !DILocation(line: 43, column: 10, scope: !164)
!164 = distinct !DILexicalBlock(scope: !158, file: !8, line: 43, column: 8)
!165 = !DILocation(line: 43, column: 9, scope: !164)
!166 = !DILocation(line: 43, column: 8, scope: !164)
!167 = !DILocation(line: 43, column: 15, scope: !164)
!168 = !DILocation(line: 44, column: 4, scope: !158)
!169 = !DILocation(line: 46, column: 11, scope: !170)
!170 = distinct !DILexicalBlock(scope: !151, file: !8, line: 46, column: 3)
!171 = !DILocation(line: 46, column: 9, scope: !170)
!172 = !DILocation(line: 46, column: 8, scope: !170)
!173 = !DILocation(line: 46, column: 15, scope: !174)
!174 = distinct !DILexicalBlock(scope: !170, file: !8, line: 46, column: 3)
!175 = !DILocation(line: 46, column: 16, scope: !174)
!176 = !DILocation(line: 46, column: 19, scope: !174)
!177 = !DILocation(line: 46, column: 32, scope: !174)
!178 = !DILocation(line: 46, column: 34, scope: !174)
!179 = !DILocation(line: 46, column: 25, scope: !174)
!180 = !DILocation(line: 46, column: 24, scope: !174)
!181 = !DILocation(line: 46, column: 38, scope: !174)
!182 = !DILocation(line: 0, scope: !174)
!183 = !DILocation(line: 46, column: 3, scope: !170)
!184 = !DILocation(line: 47, column: 9, scope: !174)
!185 = !DILocation(line: 47, column: 8, scope: !174)
!186 = !DILocation(line: 47, column: 11, scope: !174)
!187 = !DILocation(line: 47, column: 10, scope: !174)
!188 = !DILocation(line: 47, column: 5, scope: !174)
!189 = !DILocation(line: 47, column: 4, scope: !174)
!190 = !DILocation(line: 46, column: 44, scope: !174)
!191 = !DILocation(line: 46, column: 3, scope: !174)
!192 = distinct !{!192, !183, !193, !90}
!193 = !DILocation(line: 47, column: 11, scope: !170)
!194 = !DILocation(line: 48, column: 7, scope: !195)
!195 = distinct !DILexicalBlock(scope: !151, file: !8, line: 48, column: 7)
!196 = !DILocation(line: 48, column: 8, scope: !195)
!197 = !DILocation(line: 48, column: 13, scope: !195)
!198 = !DILocation(line: 49, column: 11, scope: !151)
!199 = !DILocation(line: 49, column: 6, scope: !151)
!200 = !DILocation(line: 49, column: 3, scope: !151)
!201 = !DILocation(line: 49, column: 9, scope: !151)
!202 = !DILocation(line: 50, column: 8, scope: !203)
!203 = distinct !DILexicalBlock(scope: !151, file: !8, line: 50, column: 7)
!204 = !DILocation(line: 50, column: 10, scope: !203)
!205 = !DILocation(line: 50, column: 13, scope: !203)
!206 = !DILocation(line: 50, column: 17, scope: !203)
!207 = !DILocation(line: 50, column: 20, scope: !203)
!208 = !DILocation(line: 50, column: 24, scope: !203)
!209 = !DILocation(line: 50, column: 27, scope: !203)
!210 = !DILocation(line: 50, column: 28, scope: !203)
!211 = !DILocation(line: 50, column: 34, scope: !203)
!212 = !DILocation(line: 51, column: 7, scope: !213)
!213 = distinct !DILexicalBlock(scope: !151, file: !8, line: 51, column: 7)
!214 = !DILocation(line: 51, column: 8, scope: !213)
!215 = !DILocation(line: 51, column: 13, scope: !213)
!216 = !DILocation(line: 52, column: 7, scope: !217)
!217 = distinct !DILexicalBlock(scope: !151, file: !8, line: 52, column: 7)
!218 = !DILocation(line: 52, column: 9, scope: !217)
!219 = !DILocation(line: 52, column: 11, scope: !217)
!220 = !DILocation(line: 53, column: 8, scope: !221)
!221 = distinct !DILexicalBlock(scope: !222, file: !8, line: 53, column: 8)
!222 = distinct !DILexicalBlock(scope: !217, file: !8, line: 52, column: 18)
!223 = !DILocation(line: 53, column: 10, scope: !221)
!224 = !DILocation(line: 53, column: 12, scope: !221)
!225 = !DILocation(line: 53, column: 18, scope: !221)
!226 = !DILocation(line: 53, column: 22, scope: !221)
!227 = !DILocation(line: 53, column: 23, scope: !221)
!228 = !DILocation(line: 53, column: 26, scope: !221)
!229 = !DILocation(line: 53, column: 29, scope: !221)
!230 = !DILocation(line: 53, column: 32, scope: !221)
!231 = !DILocation(line: 53, column: 37, scope: !221)
!232 = !DILocation(line: 54, column: 11, scope: !222)
!233 = !DILocation(line: 55, column: 5, scope: !222)
!234 = !DILocation(line: 56, column: 4, scope: !222)
!235 = !DILocation(line: 58, column: 8, scope: !151)
!236 = !DILocation(line: 58, column: 9, scope: !151)
!237 = !DILocation(line: 58, column: 5, scope: !151)
!238 = !DILocation(line: 59, column: 2, scope: !151)
!239 = !DILocation(line: 39, column: 15, scope: !152)
!240 = !DILocation(line: 39, column: 2, scope: !152)
!241 = distinct !{!241, !242, !243}
!242 = !DILocation(line: 39, column: 2, scope: !147)
!243 = !DILocation(line: 59, column: 2, scope: !147)
!244 = !DILocation(line: 60, column: 6, scope: !245)
!245 = distinct !DILexicalBlock(scope: !12, file: !8, line: 60, column: 6)
!246 = !DILocation(line: 60, column: 9, scope: !245)
!247 = !DILocation(line: 61, column: 3, scope: !248)
!248 = distinct !DILexicalBlock(scope: !245, file: !8, line: 60, column: 14)
!249 = !DILocation(line: 62, column: 9, scope: !250)
!250 = distinct !DILexicalBlock(scope: !248, file: !8, line: 62, column: 3)
!251 = !DILocation(line: 62, column: 8, scope: !250)
!252 = !DILocation(line: 62, column: 13, scope: !253)
!253 = distinct !DILexicalBlock(scope: !250, file: !8, line: 62, column: 3)
!254 = !DILocation(line: 62, column: 17, scope: !253)
!255 = !DILocation(line: 62, column: 16, scope: !253)
!256 = !DILocation(line: 62, column: 14, scope: !253)
!257 = !DILocation(line: 62, column: 3, scope: !250)
!258 = !DILocation(line: 62, column: 28, scope: !253)
!259 = !DILocation(line: 62, column: 32, scope: !253)
!260 = !DILocation(line: 62, column: 31, scope: !253)
!261 = !DILocation(line: 62, column: 25, scope: !253)
!262 = !DILocation(line: 62, column: 35, scope: !253)
!263 = !DILocation(line: 62, column: 21, scope: !253)
!264 = !DILocation(line: 62, column: 3, scope: !253)
!265 = distinct !{!265, !257, !266, !90}
!266 = !DILocation(line: 62, column: 37, scope: !250)
!267 = !DILocation(line: 63, column: 2, scope: !248)
!268 = !DILocation(line: 64, column: 8, scope: !269)
!269 = distinct !DILexicalBlock(scope: !12, file: !8, line: 64, column: 2)
!270 = !DILocation(line: 64, column: 7, scope: !269)
!271 = !DILocation(line: 64, column: 12, scope: !272)
!272 = distinct !DILexicalBlock(scope: !269, file: !8, line: 64, column: 2)
!273 = !DILocation(line: 64, column: 13, scope: !272)
!274 = !DILocation(line: 64, column: 2, scope: !269)
!275 = !DILocation(line: 65, column: 13, scope: !276)
!276 = distinct !DILexicalBlock(scope: !272, file: !8, line: 64, column: 22)
!277 = !DILocation(line: 65, column: 10, scope: !276)
!278 = !DILocation(line: 65, column: 15, scope: !276)
!279 = !DILocation(line: 65, column: 5, scope: !276)
!280 = !DILocation(line: 65, column: 8, scope: !276)
!281 = !DILocation(line: 66, column: 13, scope: !276)
!282 = !DILocation(line: 66, column: 10, scope: !276)
!283 = !DILocation(line: 66, column: 5, scope: !276)
!284 = !DILocation(line: 66, column: 8, scope: !276)
!285 = !DILocation(line: 67, column: 2, scope: !276)
!286 = !DILocation(line: 64, column: 18, scope: !272)
!287 = !DILocation(line: 64, column: 2, scope: !272)
!288 = distinct !{!288, !274, !289, !90}
!289 = !DILocation(line: 67, column: 2, scope: !269)
!290 = !DILocation(line: 68, column: 6, scope: !291)
!291 = distinct !DILexicalBlock(scope: !12, file: !8, line: 68, column: 6)
!292 = !DILocation(line: 68, column: 14, scope: !291)
!293 = !DILocation(line: 68, column: 44, scope: !291)
!294 = !DILocation(line: 68, column: 47, scope: !291)
!295 = !DILocation(line: 68, column: 48, scope: !291)
!296 = !DILocation(line: 68, column: 17, scope: !291)
!297 = !DILocation(line: 68, column: 52, scope: !291)
!298 = !DILocation(line: 68, column: 58, scope: !291)
!299 = !DILocation(line: 69, column: 2, scope: !12)
!300 = !DILocation(line: 70, column: 1, scope: !12)
!301 = distinct !DISubprogram(name: "hexval", scope: !8, file: !8, line: 7, type: !302, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !7, retainedNodes: !21)
!302 = !DISubroutineType(types: !303)
!303 = !{!15, !304}
!304 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!305 = !DILocalVariable(name: "c", arg: 1, scope: !301, file: !8, line: 7, type: !304)
!306 = !DILocation(line: 7, column: 28, scope: !301)
!307 = !DILocation(line: 9, column: 6, scope: !308)
!308 = distinct !DILexicalBlock(scope: !301, file: !8, line: 9, column: 6)
!309 = !DILocation(line: 9, column: 7, scope: !308)
!310 = !DILocation(line: 9, column: 11, scope: !308)
!311 = !DILocation(line: 9, column: 23, scope: !308)
!312 = !DILocation(line: 9, column: 24, scope: !308)
!313 = !DILocation(line: 9, column: 16, scope: !308)
!314 = !DILocation(line: 10, column: 4, scope: !301)
!315 = !DILocation(line: 11, column: 6, scope: !316)
!316 = distinct !DILexicalBlock(scope: !301, file: !8, line: 11, column: 6)
!317 = !DILocation(line: 11, column: 7, scope: !316)
!318 = !DILocation(line: 11, column: 11, scope: !316)
!319 = !DILocation(line: 11, column: 22, scope: !316)
!320 = !DILocation(line: 11, column: 23, scope: !316)
!321 = !DILocation(line: 11, column: 27, scope: !316)
!322 = !DILocation(line: 11, column: 15, scope: !316)
!323 = !DILocation(line: 12, column: 2, scope: !301)
!324 = !DILocation(line: 13, column: 1, scope: !301)
