; ModuleID = 'musl_inet_pton_v118.c'
source_filename = "musl_inet_pton_v118.c"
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

for.cond59:                                       ; preds = %for.inc143, %if.end58
  %36 = load ptr, ptr %s.addr, align 8, !dbg !149
  %arrayidx60 = getelementptr inbounds i8, ptr %36, i64 0, !dbg !149
  %37 = load i8, ptr %arrayidx60, align 1, !dbg !149
  %conv61 = sext i8 %37 to i32, !dbg !149
  %cmp62 = icmp eq i32 %conv61, 58, !dbg !153
  br i1 %cmp62, label %land.lhs.true64, label %if.end78, !dbg !154

land.lhs.true64:                                  ; preds = %for.cond59
  %38 = load i32, ptr %brk, align 4, !dbg !155
  %cmp65 = icmp slt i32 %38, 0, !dbg !156
  br i1 %cmp65, label %if.then67, label %if.end78, !dbg !154

if.then67:                                        ; preds = %land.lhs.true64
  %39 = load i32, ptr %i, align 4, !dbg !157
  store i32 %39, ptr %brk, align 4, !dbg !159
  %40 = load i32, ptr %i, align 4, !dbg !160
  %and = and i32 %40, 7, !dbg !161
  %idxprom68 = sext i32 %and to i64, !dbg !162
  %arrayidx69 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom68, !dbg !162
  store i16 0, ptr %arrayidx69, align 2, !dbg !163
  %41 = load ptr, ptr %s.addr, align 8, !dbg !164
  %incdec.ptr70 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !164
  store ptr %incdec.ptr70, ptr %s.addr, align 8, !dbg !164
  %42 = load i8, ptr %incdec.ptr70, align 1, !dbg !166
  %tobool71 = icmp ne i8 %42, 0, !dbg !166
  br i1 %tobool71, label %if.end73, label %if.then72, !dbg !167

if.then72:                                        ; preds = %if.then67
  br label %for.end145, !dbg !168

if.end73:                                         ; preds = %if.then67
  %43 = load i32, ptr %i, align 4, !dbg !169
  %cmp74 = icmp eq i32 %43, 7, !dbg !171
  br i1 %cmp74, label %if.then76, label %if.end77, !dbg !171

if.then76:                                        ; preds = %if.end73
  store i32 0, ptr %retval, align 4, !dbg !172
  br label %return, !dbg !172

if.end77:                                         ; preds = %if.end73
  br label %for.inc143, !dbg !173

if.end78:                                         ; preds = %land.lhs.true64, %for.cond59
  store i32 0, ptr %j, align 4, !dbg !174
  store i32 0, ptr %v, align 4, !dbg !176
  br label %for.cond79, !dbg !177

for.cond79:                                       ; preds = %for.inc93, %if.end78
  %44 = load i32, ptr %j, align 4, !dbg !178
  %cmp80 = icmp slt i32 %44, 4, !dbg !180
  br i1 %cmp80, label %land.rhs82, label %land.end89, !dbg !181

land.rhs82:                                       ; preds = %for.cond79
  %45 = load ptr, ptr %s.addr, align 8, !dbg !182
  %46 = load i32, ptr %j, align 4, !dbg !183
  %idxprom83 = sext i32 %46 to i64, !dbg !182
  %arrayidx84 = getelementptr inbounds i8, ptr %45, i64 %idxprom83, !dbg !182
  %47 = load i8, ptr %arrayidx84, align 1, !dbg !182
  %conv85 = sext i8 %47 to i32, !dbg !182
  %call86 = call i32 @hexval(i32 noundef %conv85), !dbg !184
  store i32 %call86, ptr %d, align 4, !dbg !185
  %cmp87 = icmp sge i32 %call86, 0, !dbg !186
  br label %land.end89

land.end89:                                       ; preds = %land.rhs82, %for.cond79
  %48 = phi i1 [ false, %for.cond79 ], [ %cmp87, %land.rhs82 ], !dbg !187
  br i1 %48, label %for.body90, label %for.end95, !dbg !188

for.body90:                                       ; preds = %land.end89
  %49 = load i32, ptr %v, align 4, !dbg !189
  %mul91 = mul nsw i32 16, %49, !dbg !190
  %50 = load i32, ptr %d, align 4, !dbg !191
  %add92 = add nsw i32 %mul91, %50, !dbg !192
  store i32 %add92, ptr %v, align 4, !dbg !193
  br label %for.inc93, !dbg !194

for.inc93:                                        ; preds = %for.body90
  %51 = load i32, ptr %j, align 4, !dbg !195
  %inc94 = add nsw i32 %51, 1, !dbg !195
  store i32 %inc94, ptr %j, align 4, !dbg !195
  br label %for.cond79, !dbg !196, !llvm.loop !197

for.end95:                                        ; preds = %land.end89
  %52 = load i32, ptr %j, align 4, !dbg !199
  %cmp96 = icmp eq i32 %52, 0, !dbg !201
  br i1 %cmp96, label %if.then98, label %if.end99, !dbg !201

if.then98:                                        ; preds = %for.end95
  store i32 0, ptr %retval, align 4, !dbg !202
  br label %return, !dbg !202

if.end99:                                         ; preds = %for.end95
  %53 = load i32, ptr %v, align 4, !dbg !203
  %conv100 = trunc i32 %53 to i16, !dbg !203
  %54 = load i32, ptr %i, align 4, !dbg !204
  %and101 = and i32 %54, 7, !dbg !205
  %idxprom102 = sext i32 %and101 to i64, !dbg !206
  %arrayidx103 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom102, !dbg !206
  store i16 %conv100, ptr %arrayidx103, align 2, !dbg !207
  %55 = load ptr, ptr %s.addr, align 8, !dbg !208
  %56 = load i32, ptr %j, align 4, !dbg !210
  %idxprom104 = sext i32 %56 to i64, !dbg !208
  %arrayidx105 = getelementptr inbounds i8, ptr %55, i64 %idxprom104, !dbg !208
  %57 = load i8, ptr %arrayidx105, align 1, !dbg !208
  %tobool106 = icmp ne i8 %57, 0, !dbg !208
  br i1 %tobool106, label %if.end114, label %land.lhs.true107, !dbg !211

land.lhs.true107:                                 ; preds = %if.end99
  %58 = load i32, ptr %brk, align 4, !dbg !212
  %cmp108 = icmp sge i32 %58, 0, !dbg !213
  br i1 %cmp108, label %if.then113, label %lor.lhs.false110, !dbg !214

lor.lhs.false110:                                 ; preds = %land.lhs.true107
  %59 = load i32, ptr %i, align 4, !dbg !215
  %cmp111 = icmp eq i32 %59, 7, !dbg !216
  br i1 %cmp111, label %if.then113, label %if.end114, !dbg !211

if.then113:                                       ; preds = %lor.lhs.false110, %land.lhs.true107
  br label %for.end145, !dbg !217

if.end114:                                        ; preds = %lor.lhs.false110, %if.end99
  %60 = load i32, ptr %i, align 4, !dbg !218
  %cmp115 = icmp eq i32 %60, 7, !dbg !220
  br i1 %cmp115, label %if.then117, label %if.end118, !dbg !220

if.then117:                                       ; preds = %if.end114
  store i32 0, ptr %retval, align 4, !dbg !221
  br label %return, !dbg !221

if.end118:                                        ; preds = %if.end114
  %61 = load ptr, ptr %s.addr, align 8, !dbg !222
  %62 = load i32, ptr %j, align 4, !dbg !224
  %idxprom119 = sext i32 %62 to i64, !dbg !222
  %arrayidx120 = getelementptr inbounds i8, ptr %61, i64 %idxprom119, !dbg !222
  %63 = load i8, ptr %arrayidx120, align 1, !dbg !222
  %conv121 = sext i8 %63 to i32, !dbg !222
  %cmp122 = icmp ne i32 %conv121, 58, !dbg !225
  br i1 %cmp122, label %if.then124, label %if.end139, !dbg !225

if.then124:                                       ; preds = %if.end118
  %64 = load ptr, ptr %s.addr, align 8, !dbg !226
  %65 = load i32, ptr %j, align 4, !dbg !229
  %idxprom125 = sext i32 %65 to i64, !dbg !226
  %arrayidx126 = getelementptr inbounds i8, ptr %64, i64 %idxprom125, !dbg !226
  %66 = load i8, ptr %arrayidx126, align 1, !dbg !226
  %conv127 = sext i8 %66 to i32, !dbg !226
  %cmp128 = icmp ne i32 %conv127, 46, !dbg !230
  br i1 %cmp128, label %if.then136, label %lor.lhs.false130, !dbg !231

lor.lhs.false130:                                 ; preds = %if.then124
  %67 = load i32, ptr %i, align 4, !dbg !232
  %cmp131 = icmp slt i32 %67, 6, !dbg !233
  br i1 %cmp131, label %land.lhs.true133, label %if.end137, !dbg !234

land.lhs.true133:                                 ; preds = %lor.lhs.false130
  %68 = load i32, ptr %brk, align 4, !dbg !235
  %cmp134 = icmp slt i32 %68, 0, !dbg !236
  br i1 %cmp134, label %if.then136, label %if.end137, !dbg !231

if.then136:                                       ; preds = %land.lhs.true133, %if.then124
  store i32 0, ptr %retval, align 4, !dbg !237
  br label %return, !dbg !237

if.end137:                                        ; preds = %land.lhs.true133, %lor.lhs.false130
  store i32 1, ptr %need_v4, align 4, !dbg !238
  %69 = load i32, ptr %i, align 4, !dbg !239
  %inc138 = add nsw i32 %69, 1, !dbg !239
  store i32 %inc138, ptr %i, align 4, !dbg !239
  br label %for.end145, !dbg !240

if.end139:                                        ; preds = %if.end118
  %70 = load i32, ptr %j, align 4, !dbg !241
  %add140 = add nsw i32 %70, 1, !dbg !242
  %71 = load ptr, ptr %s.addr, align 8, !dbg !243
  %idx.ext141 = sext i32 %add140 to i64, !dbg !243
  %add.ptr142 = getelementptr inbounds i8, ptr %71, i64 %idx.ext141, !dbg !243
  store ptr %add.ptr142, ptr %s.addr, align 8, !dbg !243
  br label %for.inc143, !dbg !244

for.inc143:                                       ; preds = %if.end139, %if.end77
  %72 = load i32, ptr %i, align 4, !dbg !245
  %inc144 = add nsw i32 %72, 1, !dbg !245
  store i32 %inc144, ptr %i, align 4, !dbg !245
  br label %for.cond59, !dbg !246, !llvm.loop !247

for.end145:                                       ; preds = %if.end137, %if.then113, %if.then72
  %73 = load i32, ptr %brk, align 4, !dbg !250
  %cmp146 = icmp sge i32 %73, 0, !dbg !252
  br i1 %cmp146, label %if.then148, label %if.end180, !dbg !252

if.then148:                                       ; preds = %for.end145
  %arraydecay = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !253
  %74 = load i32, ptr %brk, align 4, !dbg !253
  %idx.ext149 = sext i32 %74 to i64, !dbg !253
  %add.ptr150 = getelementptr inbounds i16, ptr %arraydecay, i64 %idx.ext149, !dbg !253
  %add.ptr151 = getelementptr inbounds i16, ptr %add.ptr150, i64 7, !dbg !253
  %75 = load i32, ptr %i, align 4, !dbg !253
  %idx.ext152 = sext i32 %75 to i64, !dbg !253
  %idx.neg = sub i64 0, %idx.ext152, !dbg !253
  %add.ptr153 = getelementptr inbounds i16, ptr %add.ptr151, i64 %idx.neg, !dbg !253
  %arraydecay154 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !253
  %76 = load i32, ptr %brk, align 4, !dbg !253
  %idx.ext155 = sext i32 %76 to i64, !dbg !253
  %add.ptr156 = getelementptr inbounds i16, ptr %arraydecay154, i64 %idx.ext155, !dbg !253
  %77 = load i32, ptr %i, align 4, !dbg !253
  %add157 = add nsw i32 %77, 1, !dbg !253
  %78 = load i32, ptr %brk, align 4, !dbg !253
  %sub158 = sub nsw i32 %add157, %78, !dbg !253
  %mul159 = mul nsw i32 2, %sub158, !dbg !253
  %conv160 = sext i32 %mul159 to i64, !dbg !253
  %arraydecay161 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !253
  %79 = load i32, ptr %brk, align 4, !dbg !253
  %idx.ext162 = sext i32 %79 to i64, !dbg !253
  %add.ptr163 = getelementptr inbounds i16, ptr %arraydecay161, i64 %idx.ext162, !dbg !253
  %add.ptr164 = getelementptr inbounds i16, ptr %add.ptr163, i64 7, !dbg !253
  %80 = load i32, ptr %i, align 4, !dbg !253
  %idx.ext165 = sext i32 %80 to i64, !dbg !253
  %idx.neg166 = sub i64 0, %idx.ext165, !dbg !253
  %add.ptr167 = getelementptr inbounds i16, ptr %add.ptr164, i64 %idx.neg166, !dbg !253
  %81 = call i64 @llvm.objectsize.i64.p0(ptr %add.ptr167, i1 false, i1 true, i1 false), !dbg !253
  %call168 = call ptr @__memmove_chk(ptr noundef %add.ptr153, ptr noundef %add.ptr156, i64 noundef %conv160, i64 noundef %81) #6, !dbg !253
  store i32 0, ptr %j, align 4, !dbg !255
  br label %for.cond169, !dbg !257

for.cond169:                                      ; preds = %for.inc177, %if.then148
  %82 = load i32, ptr %j, align 4, !dbg !258
  %83 = load i32, ptr %i, align 4, !dbg !260
  %sub170 = sub nsw i32 7, %83, !dbg !261
  %cmp171 = icmp slt i32 %82, %sub170, !dbg !262
  br i1 %cmp171, label %for.body173, label %for.end179, !dbg !263

for.body173:                                      ; preds = %for.cond169
  %84 = load i32, ptr %brk, align 4, !dbg !264
  %85 = load i32, ptr %j, align 4, !dbg !265
  %add174 = add nsw i32 %84, %85, !dbg !266
  %idxprom175 = sext i32 %add174 to i64, !dbg !267
  %arrayidx176 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom175, !dbg !267
  store i16 0, ptr %arrayidx176, align 2, !dbg !268
  br label %for.inc177, !dbg !267

for.inc177:                                       ; preds = %for.body173
  %86 = load i32, ptr %j, align 4, !dbg !269
  %inc178 = add nsw i32 %86, 1, !dbg !269
  store i32 %inc178, ptr %j, align 4, !dbg !269
  br label %for.cond169, !dbg !270, !llvm.loop !271

for.end179:                                       ; preds = %for.cond169
  br label %if.end180, !dbg !273

if.end180:                                        ; preds = %for.end179, %for.end145
  store i32 0, ptr %j, align 4, !dbg !274
  br label %for.cond181, !dbg !276

for.cond181:                                      ; preds = %for.inc194, %if.end180
  %87 = load i32, ptr %j, align 4, !dbg !277
  %cmp182 = icmp slt i32 %87, 8, !dbg !279
  br i1 %cmp182, label %for.body184, label %for.end196, !dbg !280

for.body184:                                      ; preds = %for.cond181
  %88 = load i32, ptr %j, align 4, !dbg !281
  %idxprom185 = sext i32 %88 to i64, !dbg !283
  %arrayidx186 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom185, !dbg !283
  %89 = load i16, ptr %arrayidx186, align 2, !dbg !283
  %conv187 = zext i16 %89 to i32, !dbg !283
  %shr = ashr i32 %conv187, 8, !dbg !284
  %conv188 = trunc i32 %shr to i8, !dbg !283
  %90 = load ptr, ptr %a, align 8, !dbg !285
  %incdec.ptr189 = getelementptr inbounds nuw i8, ptr %90, i32 1, !dbg !285
  store ptr %incdec.ptr189, ptr %a, align 8, !dbg !285
  store i8 %conv188, ptr %90, align 1, !dbg !286
  %91 = load i32, ptr %j, align 4, !dbg !287
  %idxprom190 = sext i32 %91 to i64, !dbg !288
  %arrayidx191 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom190, !dbg !288
  %92 = load i16, ptr %arrayidx191, align 2, !dbg !288
  %conv192 = trunc i16 %92 to i8, !dbg !288
  %93 = load ptr, ptr %a, align 8, !dbg !289
  %incdec.ptr193 = getelementptr inbounds nuw i8, ptr %93, i32 1, !dbg !289
  store ptr %incdec.ptr193, ptr %a, align 8, !dbg !289
  store i8 %conv192, ptr %93, align 1, !dbg !290
  br label %for.inc194, !dbg !291

for.inc194:                                       ; preds = %for.body184
  %94 = load i32, ptr %j, align 4, !dbg !292
  %inc195 = add nsw i32 %94, 1, !dbg !292
  store i32 %inc195, ptr %j, align 4, !dbg !292
  br label %for.cond181, !dbg !293, !llvm.loop !294

for.end196:                                       ; preds = %for.cond181
  %95 = load i32, ptr %need_v4, align 4, !dbg !296
  %tobool197 = icmp ne i32 %95, 0, !dbg !296
  br i1 %tobool197, label %land.lhs.true198, label %if.end204, !dbg !298

land.lhs.true198:                                 ; preds = %for.end196
  %96 = load ptr, ptr %s.addr, align 8, !dbg !299
  %97 = load ptr, ptr %a, align 8, !dbg !300
  %add.ptr199 = getelementptr inbounds i8, ptr %97, i64 -4, !dbg !301
  %call200 = call i32 @inet_pton(i32 noundef 2, ptr noundef %96, ptr noundef %add.ptr199), !dbg !302
  %cmp201 = icmp sle i32 %call200, 0, !dbg !303
  br i1 %cmp201, label %if.then203, label %if.end204, !dbg !298

if.then203:                                       ; preds = %land.lhs.true198
  store i32 0, ptr %retval, align 4, !dbg !304
  br label %return, !dbg !304

if.end204:                                        ; preds = %land.lhs.true198, %for.end196
  store i32 1, ptr %retval, align 4, !dbg !305
  br label %return, !dbg !305

return:                                           ; preds = %if.end204, %if.then203, %if.then136, %if.then117, %if.then98, %if.then76, %if.then57, %if.then46, %for.end43, %if.then38, %if.then31, %if.then19
  %98 = load i32, ptr %retval, align 4, !dbg !306
  ret i32 %98, !dbg !306
}

; Function Attrs: nounwind willreturn memory(read)
declare i32 @isdigit(i32 noundef) #1

declare ptr @__error() #2

; Function Attrs: noinline nounwind ssp uwtable(sync)
define internal i32 @hexval(i32 noundef %c) #0 !dbg !307 {
entry:
  %retval = alloca i32, align 4
  %c.addr = alloca i32, align 4
  store i32 %c, ptr %c.addr, align 4
    #dbg_declare(ptr %c.addr, !311, !DIExpression(), !312)
  %0 = load i32, ptr %c.addr, align 4, !dbg !313
  %sub = sub i32 %0, 48, !dbg !315
  %cmp = icmp ult i32 %sub, 10, !dbg !316
  br i1 %cmp, label %if.then, label %if.end, !dbg !316

if.then:                                          ; preds = %entry
  %1 = load i32, ptr %c.addr, align 4, !dbg !317
  %sub1 = sub i32 %1, 48, !dbg !318
  store i32 %sub1, ptr %retval, align 4, !dbg !319
  br label %return, !dbg !319

if.end:                                           ; preds = %entry
  %2 = load i32, ptr %c.addr, align 4, !dbg !320
  %or = or i32 %2, 32, !dbg !320
  store i32 %or, ptr %c.addr, align 4, !dbg !320
  %3 = load i32, ptr %c.addr, align 4, !dbg !321
  %sub2 = sub i32 %3, 97, !dbg !323
  %cmp3 = icmp ult i32 %sub2, 6, !dbg !324
  br i1 %cmp3, label %if.then4, label %if.end6, !dbg !324

if.then4:                                         ; preds = %if.end
  %4 = load i32, ptr %c.addr, align 4, !dbg !325
  %sub5 = sub i32 %4, 97, !dbg !326
  %add = add i32 %sub5, 10, !dbg !327
  store i32 %add, ptr %retval, align 4, !dbg !328
  br label %return, !dbg !328

if.end6:                                          ; preds = %if.end
  store i32 -1, ptr %retval, align 4, !dbg !329
  br label %return, !dbg !329

return:                                           ; preds = %if.end6, %if.then4, %if.then
  %5 = load i32, ptr %retval, align 4, !dbg !330
  ret i32 %5, !dbg !330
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
!8 = !DIFile(filename: "musl_inet_pton_v118.c", directory: ".", checksumkind: CSK_MD5, checksum: "c010cccf46a303f5dd2f9d95b86e2178")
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
!161 = !DILocation(line: 42, column: 8, scope: !158)
!162 = !DILocation(line: 42, column: 4, scope: !158)
!163 = !DILocation(line: 42, column: 11, scope: !158)
!164 = !DILocation(line: 43, column: 10, scope: !165)
!165 = distinct !DILexicalBlock(scope: !158, file: !8, line: 43, column: 8)
!166 = !DILocation(line: 43, column: 9, scope: !165)
!167 = !DILocation(line: 43, column: 8, scope: !165)
!168 = !DILocation(line: 43, column: 15, scope: !165)
!169 = !DILocation(line: 44, column: 8, scope: !170)
!170 = distinct !DILexicalBlock(scope: !158, file: !8, line: 44, column: 8)
!171 = !DILocation(line: 44, column: 9, scope: !170)
!172 = !DILocation(line: 44, column: 14, scope: !170)
!173 = !DILocation(line: 45, column: 4, scope: !158)
!174 = !DILocation(line: 47, column: 11, scope: !175)
!175 = distinct !DILexicalBlock(scope: !151, file: !8, line: 47, column: 3)
!176 = !DILocation(line: 47, column: 9, scope: !175)
!177 = !DILocation(line: 47, column: 8, scope: !175)
!178 = !DILocation(line: 47, column: 15, scope: !179)
!179 = distinct !DILexicalBlock(scope: !175, file: !8, line: 47, column: 3)
!180 = !DILocation(line: 47, column: 16, scope: !179)
!181 = !DILocation(line: 47, column: 19, scope: !179)
!182 = !DILocation(line: 47, column: 32, scope: !179)
!183 = !DILocation(line: 47, column: 34, scope: !179)
!184 = !DILocation(line: 47, column: 25, scope: !179)
!185 = !DILocation(line: 47, column: 24, scope: !179)
!186 = !DILocation(line: 47, column: 38, scope: !179)
!187 = !DILocation(line: 0, scope: !179)
!188 = !DILocation(line: 47, column: 3, scope: !175)
!189 = !DILocation(line: 48, column: 9, scope: !179)
!190 = !DILocation(line: 48, column: 8, scope: !179)
!191 = !DILocation(line: 48, column: 11, scope: !179)
!192 = !DILocation(line: 48, column: 10, scope: !179)
!193 = !DILocation(line: 48, column: 5, scope: !179)
!194 = !DILocation(line: 48, column: 4, scope: !179)
!195 = !DILocation(line: 47, column: 44, scope: !179)
!196 = !DILocation(line: 47, column: 3, scope: !179)
!197 = distinct !{!197, !188, !198, !90}
!198 = !DILocation(line: 48, column: 11, scope: !175)
!199 = !DILocation(line: 49, column: 7, scope: !200)
!200 = distinct !DILexicalBlock(scope: !151, file: !8, line: 49, column: 7)
!201 = !DILocation(line: 49, column: 8, scope: !200)
!202 = !DILocation(line: 49, column: 13, scope: !200)
!203 = !DILocation(line: 50, column: 13, scope: !151)
!204 = !DILocation(line: 50, column: 6, scope: !151)
!205 = !DILocation(line: 50, column: 7, scope: !151)
!206 = !DILocation(line: 50, column: 3, scope: !151)
!207 = !DILocation(line: 50, column: 11, scope: !151)
!208 = !DILocation(line: 51, column: 8, scope: !209)
!209 = distinct !DILexicalBlock(scope: !151, file: !8, line: 51, column: 7)
!210 = !DILocation(line: 51, column: 10, scope: !209)
!211 = !DILocation(line: 51, column: 13, scope: !209)
!212 = !DILocation(line: 51, column: 17, scope: !209)
!213 = !DILocation(line: 51, column: 20, scope: !209)
!214 = !DILocation(line: 51, column: 24, scope: !209)
!215 = !DILocation(line: 51, column: 27, scope: !209)
!216 = !DILocation(line: 51, column: 28, scope: !209)
!217 = !DILocation(line: 51, column: 34, scope: !209)
!218 = !DILocation(line: 52, column: 7, scope: !219)
!219 = distinct !DILexicalBlock(scope: !151, file: !8, line: 52, column: 7)
!220 = !DILocation(line: 52, column: 8, scope: !219)
!221 = !DILocation(line: 52, column: 13, scope: !219)
!222 = !DILocation(line: 53, column: 7, scope: !223)
!223 = distinct !DILexicalBlock(scope: !151, file: !8, line: 53, column: 7)
!224 = !DILocation(line: 53, column: 9, scope: !223)
!225 = !DILocation(line: 53, column: 11, scope: !223)
!226 = !DILocation(line: 54, column: 8, scope: !227)
!227 = distinct !DILexicalBlock(scope: !228, file: !8, line: 54, column: 8)
!228 = distinct !DILexicalBlock(scope: !223, file: !8, line: 53, column: 18)
!229 = !DILocation(line: 54, column: 10, scope: !227)
!230 = !DILocation(line: 54, column: 12, scope: !227)
!231 = !DILocation(line: 54, column: 18, scope: !227)
!232 = !DILocation(line: 54, column: 22, scope: !227)
!233 = !DILocation(line: 54, column: 23, scope: !227)
!234 = !DILocation(line: 54, column: 26, scope: !227)
!235 = !DILocation(line: 54, column: 29, scope: !227)
!236 = !DILocation(line: 54, column: 32, scope: !227)
!237 = !DILocation(line: 54, column: 37, scope: !227)
!238 = !DILocation(line: 55, column: 11, scope: !228)
!239 = !DILocation(line: 56, column: 5, scope: !228)
!240 = !DILocation(line: 57, column: 4, scope: !228)
!241 = !DILocation(line: 59, column: 8, scope: !151)
!242 = !DILocation(line: 59, column: 9, scope: !151)
!243 = !DILocation(line: 59, column: 5, scope: !151)
!244 = !DILocation(line: 60, column: 2, scope: !151)
!245 = !DILocation(line: 39, column: 15, scope: !152)
!246 = !DILocation(line: 39, column: 2, scope: !152)
!247 = distinct !{!247, !248, !249}
!248 = !DILocation(line: 39, column: 2, scope: !147)
!249 = !DILocation(line: 60, column: 2, scope: !147)
!250 = !DILocation(line: 61, column: 6, scope: !251)
!251 = distinct !DILexicalBlock(scope: !12, file: !8, line: 61, column: 6)
!252 = !DILocation(line: 61, column: 9, scope: !251)
!253 = !DILocation(line: 62, column: 3, scope: !254)
!254 = distinct !DILexicalBlock(scope: !251, file: !8, line: 61, column: 14)
!255 = !DILocation(line: 63, column: 9, scope: !256)
!256 = distinct !DILexicalBlock(scope: !254, file: !8, line: 63, column: 3)
!257 = !DILocation(line: 63, column: 8, scope: !256)
!258 = !DILocation(line: 63, column: 13, scope: !259)
!259 = distinct !DILexicalBlock(scope: !256, file: !8, line: 63, column: 3)
!260 = !DILocation(line: 63, column: 17, scope: !259)
!261 = !DILocation(line: 63, column: 16, scope: !259)
!262 = !DILocation(line: 63, column: 14, scope: !259)
!263 = !DILocation(line: 63, column: 3, scope: !256)
!264 = !DILocation(line: 63, column: 28, scope: !259)
!265 = !DILocation(line: 63, column: 32, scope: !259)
!266 = !DILocation(line: 63, column: 31, scope: !259)
!267 = !DILocation(line: 63, column: 25, scope: !259)
!268 = !DILocation(line: 63, column: 35, scope: !259)
!269 = !DILocation(line: 63, column: 21, scope: !259)
!270 = !DILocation(line: 63, column: 3, scope: !259)
!271 = distinct !{!271, !263, !272, !90}
!272 = !DILocation(line: 63, column: 37, scope: !256)
!273 = !DILocation(line: 64, column: 2, scope: !254)
!274 = !DILocation(line: 65, column: 8, scope: !275)
!275 = distinct !DILexicalBlock(scope: !12, file: !8, line: 65, column: 2)
!276 = !DILocation(line: 65, column: 7, scope: !275)
!277 = !DILocation(line: 65, column: 12, scope: !278)
!278 = distinct !DILexicalBlock(scope: !275, file: !8, line: 65, column: 2)
!279 = !DILocation(line: 65, column: 13, scope: !278)
!280 = !DILocation(line: 65, column: 2, scope: !275)
!281 = !DILocation(line: 66, column: 13, scope: !282)
!282 = distinct !DILexicalBlock(scope: !278, file: !8, line: 65, column: 22)
!283 = !DILocation(line: 66, column: 10, scope: !282)
!284 = !DILocation(line: 66, column: 15, scope: !282)
!285 = !DILocation(line: 66, column: 5, scope: !282)
!286 = !DILocation(line: 66, column: 8, scope: !282)
!287 = !DILocation(line: 67, column: 13, scope: !282)
!288 = !DILocation(line: 67, column: 10, scope: !282)
!289 = !DILocation(line: 67, column: 5, scope: !282)
!290 = !DILocation(line: 67, column: 8, scope: !282)
!291 = !DILocation(line: 68, column: 2, scope: !282)
!292 = !DILocation(line: 65, column: 18, scope: !278)
!293 = !DILocation(line: 65, column: 2, scope: !278)
!294 = distinct !{!294, !280, !295, !90}
!295 = !DILocation(line: 68, column: 2, scope: !275)
!296 = !DILocation(line: 69, column: 6, scope: !297)
!297 = distinct !DILexicalBlock(scope: !12, file: !8, line: 69, column: 6)
!298 = !DILocation(line: 69, column: 14, scope: !297)
!299 = !DILocation(line: 69, column: 44, scope: !297)
!300 = !DILocation(line: 69, column: 47, scope: !297)
!301 = !DILocation(line: 69, column: 48, scope: !297)
!302 = !DILocation(line: 69, column: 17, scope: !297)
!303 = !DILocation(line: 69, column: 52, scope: !297)
!304 = !DILocation(line: 69, column: 58, scope: !297)
!305 = !DILocation(line: 70, column: 2, scope: !12)
!306 = !DILocation(line: 71, column: 1, scope: !12)
!307 = distinct !DISubprogram(name: "hexval", scope: !8, file: !8, line: 7, type: !308, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !7, retainedNodes: !21)
!308 = !DISubroutineType(types: !309)
!309 = !{!15, !310}
!310 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!311 = !DILocalVariable(name: "c", arg: 1, scope: !307, file: !8, line: 7, type: !310)
!312 = !DILocation(line: 7, column: 28, scope: !307)
!313 = !DILocation(line: 9, column: 6, scope: !314)
!314 = distinct !DILexicalBlock(scope: !307, file: !8, line: 9, column: 6)
!315 = !DILocation(line: 9, column: 7, scope: !314)
!316 = !DILocation(line: 9, column: 11, scope: !314)
!317 = !DILocation(line: 9, column: 23, scope: !314)
!318 = !DILocation(line: 9, column: 24, scope: !314)
!319 = !DILocation(line: 9, column: 16, scope: !314)
!320 = !DILocation(line: 10, column: 4, scope: !307)
!321 = !DILocation(line: 11, column: 6, scope: !322)
!322 = distinct !DILexicalBlock(scope: !307, file: !8, line: 11, column: 6)
!323 = !DILocation(line: 11, column: 7, scope: !322)
!324 = !DILocation(line: 11, column: 11, scope: !322)
!325 = !DILocation(line: 11, column: 22, scope: !322)
!326 = !DILocation(line: 11, column: 23, scope: !322)
!327 = !DILocation(line: 11, column: 27, scope: !322)
!328 = !DILocation(line: 11, column: 15, scope: !322)
!329 = !DILocation(line: 12, column: 2, scope: !307)
!330 = !DILocation(line: 13, column: 1, scope: !307)
