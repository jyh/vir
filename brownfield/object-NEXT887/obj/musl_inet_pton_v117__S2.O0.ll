; ModuleID = 'musl_inet_pton_v117__S2.c'
source_filename = "musl_inet_pton_v117__S2.c"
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

for.cond:                                         ; preds = %for.inc41, %if.then
  %2 = load i32, ptr %i, align 4, !dbg !61
  %cmp1 = icmp slt i32 %2, 4, !dbg !63
  br i1 %cmp1, label %for.body, label %for.end43, !dbg !64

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
  %conv = sext i8 %6 to i32, !dbg !74
  %call = call i32 @isdigit(i32 noundef %conv) #5, !dbg !76
  %tobool = icmp ne i32 %call, 0, !dbg !73
  br label %land.end

land.end:                                         ; preds = %land.rhs, %for.cond2
  %7 = phi i1 [ false, %for.cond2 ], [ %tobool, %land.rhs ], !dbg !77
  br i1 %7, label %for.body4, label %for.end, !dbg !78

for.body4:                                        ; preds = %land.end
  %8 = load i32, ptr %v, align 4, !dbg !79
  %mul = mul nsw i32 10, %8, !dbg !80
  %9 = load ptr, ptr %s.addr, align 8, !dbg !81
  %10 = load i32, ptr %j, align 4, !dbg !82
  %idxprom5 = sext i32 %10 to i64, !dbg !81
  %arrayidx6 = getelementptr inbounds i8, ptr %9, i64 %idxprom5, !dbg !81
  %11 = load i8, ptr %arrayidx6, align 1, !dbg !81
  %conv7 = sext i8 %11 to i32, !dbg !81
  %add = add nsw i32 %mul, %conv7, !dbg !83
  %sub = sub nsw i32 %add, 48, !dbg !84
  store i32 %sub, ptr %v, align 4, !dbg !85
  br label %for.inc, !dbg !86

for.inc:                                          ; preds = %for.body4
  %12 = load i32, ptr %j, align 4, !dbg !87
  %inc = add nsw i32 %12, 1, !dbg !87
  store i32 %inc, ptr %j, align 4, !dbg !87
  br label %for.cond2, !dbg !88, !llvm.loop !89

for.end:                                          ; preds = %land.end
  %13 = load i32, ptr %j, align 4, !dbg !92
  %cmp8 = icmp eq i32 %13, 0, !dbg !94
  br i1 %cmp8, label %if.then19, label %lor.lhs.false, !dbg !95

lor.lhs.false:                                    ; preds = %for.end
  %14 = load i32, ptr %j, align 4, !dbg !96
  %cmp10 = icmp sgt i32 %14, 1, !dbg !97
  br i1 %cmp10, label %land.lhs.true, label %lor.lhs.false16, !dbg !98

land.lhs.true:                                    ; preds = %lor.lhs.false
  %15 = load ptr, ptr %s.addr, align 8, !dbg !99
  %arrayidx12 = getelementptr inbounds i8, ptr %15, i64 0, !dbg !99
  %16 = load i8, ptr %arrayidx12, align 1, !dbg !99
  %conv13 = sext i8 %16 to i32, !dbg !99
  %cmp14 = icmp eq i32 %conv13, 48, !dbg !100
  br i1 %cmp14, label %if.then19, label %lor.lhs.false16, !dbg !101

lor.lhs.false16:                                  ; preds = %land.lhs.true, %lor.lhs.false
  %17 = load i32, ptr %v, align 4, !dbg !102
  %cmp17 = icmp sgt i32 %17, 255, !dbg !103
  br i1 %cmp17, label %if.then19, label %if.end, !dbg !101

if.then19:                                        ; preds = %lor.lhs.false16, %land.lhs.true, %for.end
  store i32 0, ptr %retval, align 4, !dbg !104
  br label %return, !dbg !104

if.end:                                           ; preds = %lor.lhs.false16
  %18 = load i32, ptr %v, align 4, !dbg !105
  %conv20 = trunc i32 %18 to i8, !dbg !105
  %19 = load ptr, ptr %a, align 8, !dbg !106
  %20 = load i32, ptr %i, align 4, !dbg !107
  %idxprom21 = sext i32 %20 to i64, !dbg !106
  %arrayidx22 = getelementptr inbounds i8, ptr %19, i64 %idxprom21, !dbg !106
  store i8 %conv20, ptr %arrayidx22, align 1, !dbg !108
  %21 = load ptr, ptr %s.addr, align 8, !dbg !109
  %22 = load i32, ptr %j, align 4, !dbg !111
  %idxprom23 = sext i32 %22 to i64, !dbg !109
  %arrayidx24 = getelementptr inbounds i8, ptr %21, i64 %idxprom23, !dbg !109
  %23 = load i8, ptr %arrayidx24, align 1, !dbg !109
  %conv25 = sext i8 %23 to i32, !dbg !109
  %cmp26 = icmp eq i32 %conv25, 0, !dbg !112
  br i1 %cmp26, label %land.lhs.true28, label %if.end32, !dbg !113

land.lhs.true28:                                  ; preds = %if.end
  %24 = load i32, ptr %i, align 4, !dbg !114
  %cmp29 = icmp eq i32 %24, 3, !dbg !115
  br i1 %cmp29, label %if.then31, label %if.end32, !dbg !113

if.then31:                                        ; preds = %land.lhs.true28
  store i32 1, ptr %retval, align 4, !dbg !116
  br label %return, !dbg !116

if.end32:                                         ; preds = %land.lhs.true28, %if.end
  %25 = load ptr, ptr %s.addr, align 8, !dbg !117
  %26 = load i32, ptr %j, align 4, !dbg !119
  %idxprom33 = sext i32 %26 to i64, !dbg !117
  %arrayidx34 = getelementptr inbounds i8, ptr %25, i64 %idxprom33, !dbg !117
  %27 = load i8, ptr %arrayidx34, align 1, !dbg !117
  %conv35 = sext i8 %27 to i32, !dbg !117
  %cmp36 = icmp ne i32 %conv35, 46, !dbg !120
  br i1 %cmp36, label %if.then38, label %if.end39, !dbg !120

if.then38:                                        ; preds = %if.end32
  store i32 0, ptr %retval, align 4, !dbg !121
  br label %return, !dbg !121

if.end39:                                         ; preds = %if.end32
  %28 = load i32, ptr %j, align 4, !dbg !122
  %add40 = add nsw i32 %28, 1, !dbg !123
  %29 = load ptr, ptr %s.addr, align 8, !dbg !124
  %idx.ext = sext i32 %add40 to i64, !dbg !124
  %add.ptr = getelementptr inbounds i8, ptr %29, i64 %idx.ext, !dbg !124
  store ptr %add.ptr, ptr %s.addr, align 8, !dbg !124
  br label %for.inc41, !dbg !125

for.inc41:                                        ; preds = %if.end39
  %30 = load i32, ptr %i, align 4, !dbg !126
  %inc42 = add nsw i32 %30, 1, !dbg !126
  store i32 %inc42, ptr %i, align 4, !dbg !126
  br label %for.cond, !dbg !127, !llvm.loop !128

for.end43:                                        ; preds = %for.cond
  store i32 0, ptr %retval, align 4, !dbg !130
  br label %return, !dbg !130

if.else:                                          ; preds = %entry
  %31 = load i32, ptr %af.addr, align 4, !dbg !131
  %cmp44 = icmp ne i32 %31, 30, !dbg !133
  br i1 %cmp44, label %if.then46, label %if.end48, !dbg !133

if.then46:                                        ; preds = %if.else
  %call47 = call ptr @__error(), !dbg !134
  store i32 47, ptr %call47, align 4, !dbg !136
  store i32 -1, ptr %retval, align 4, !dbg !137
  br label %return, !dbg !137

if.end48:                                         ; preds = %if.else
  br label %if.end49

if.end49:                                         ; preds = %if.end48
  %32 = load ptr, ptr %s.addr, align 8, !dbg !138
  %33 = load i8, ptr %32, align 1, !dbg !140
  %conv50 = sext i8 %33 to i32, !dbg !140
  %cmp51 = icmp eq i32 %conv50, 58, !dbg !141
  br i1 %cmp51, label %land.lhs.true53, label %if.end58, !dbg !142

land.lhs.true53:                                  ; preds = %if.end49
  %34 = load ptr, ptr %s.addr, align 8, !dbg !143
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %34, i32 1, !dbg !143
  store ptr %incdec.ptr, ptr %s.addr, align 8, !dbg !143
  %35 = load i8, ptr %incdec.ptr, align 1, !dbg !144
  %conv54 = sext i8 %35 to i32, !dbg !144
  %cmp55 = icmp ne i32 %conv54, 58, !dbg !145
  br i1 %cmp55, label %if.then57, label %if.end58, !dbg !142

if.then57:                                        ; preds = %land.lhs.true53
  store i32 0, ptr %retval, align 4, !dbg !146
  br label %return, !dbg !146

if.end58:                                         ; preds = %land.lhs.true53, %if.end49
  store i32 0, ptr %i, align 4, !dbg !147
  br label %for.cond59, !dbg !149

for.cond59:                                       ; preds = %for.inc160, %if.end58
  %36 = load ptr, ptr %s.addr, align 8, !dbg !150
  %arrayidx60 = getelementptr inbounds i8, ptr %36, i64 0, !dbg !150
  %37 = load i8, ptr %arrayidx60, align 1, !dbg !150
  %conv61 = sext i8 %37 to i32, !dbg !150
  %cmp62 = icmp eq i32 %conv61, 58, !dbg !154
  br i1 %cmp62, label %land.lhs.true64, label %if.end74, !dbg !155

land.lhs.true64:                                  ; preds = %for.cond59
  %38 = load i32, ptr %brk, align 4, !dbg !156
  %cmp65 = icmp slt i32 %38, 0, !dbg !157
  br i1 %cmp65, label %if.then67, label %if.end74, !dbg !155

if.then67:                                        ; preds = %land.lhs.true64
  %39 = load i32, ptr %i, align 4, !dbg !158
  store i32 %39, ptr %brk, align 4, !dbg !160
  %40 = load i32, ptr %i, align 4, !dbg !161
  %idxprom68 = sext i32 %40 to i64, !dbg !162
  %arrayidx69 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom68, !dbg !162
  store i16 0, ptr %arrayidx69, align 2, !dbg !163
  %41 = load ptr, ptr %s.addr, align 8, !dbg !164
  %incdec.ptr70 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !164
  store ptr %incdec.ptr70, ptr %s.addr, align 8, !dbg !164
  %42 = load i8, ptr %incdec.ptr70, align 1, !dbg !166
  %tobool71 = icmp ne i8 %42, 0, !dbg !166
  br i1 %tobool71, label %if.end73, label %if.then72, !dbg !167

if.then72:                                        ; preds = %if.then67
  br label %for.end162, !dbg !168

if.end73:                                         ; preds = %if.then67
  br label %for.inc160, !dbg !169

if.end74:                                         ; preds = %land.lhs.true64, %for.cond59
  store i32 0, ptr %j, align 4, !dbg !170
  store i32 0, ptr %v, align 4, !dbg !172
  br label %for.cond75, !dbg !173

for.cond75:                                       ; preds = %for.inc111, %if.end74
  %43 = load i32, ptr %j, align 4, !dbg !174
  %cmp76 = icmp slt i32 %43, 4, !dbg !176
  br i1 %cmp76, label %land.rhs78, label %land.end107, !dbg !177

land.rhs78:                                       ; preds = %for.cond75
  %44 = load ptr, ptr %s.addr, align 8, !dbg !178
  %45 = load i32, ptr %j, align 4, !dbg !179
  %idxprom79 = sext i32 %45 to i64, !dbg !178
  %arrayidx80 = getelementptr inbounds i8, ptr %44, i64 %idxprom79, !dbg !178
  %46 = load i8, ptr %arrayidx80, align 1, !dbg !178
  %conv81 = sext i8 %46 to i32, !dbg !180
  %sub82 = sub i32 %conv81, 48, !dbg !181
  %cmp83 = icmp ult i32 %sub82, 10, !dbg !182
  br i1 %cmp83, label %cond.true, label %cond.false, !dbg !183

cond.true:                                        ; preds = %land.rhs78
  %47 = load ptr, ptr %s.addr, align 8, !dbg !184
  %48 = load i32, ptr %j, align 4, !dbg !185
  %idxprom85 = sext i32 %48 to i64, !dbg !184
  %arrayidx86 = getelementptr inbounds i8, ptr %47, i64 %idxprom85, !dbg !184
  %49 = load i8, ptr %arrayidx86, align 1, !dbg !184
  %conv87 = sext i8 %49 to i32, !dbg !186
  %sub88 = sub i32 %conv87, 48, !dbg !187
  br label %cond.end103, !dbg !183

cond.false:                                       ; preds = %land.rhs78
  %50 = load ptr, ptr %s.addr, align 8, !dbg !188
  %51 = load i32, ptr %j, align 4, !dbg !189
  %idxprom89 = sext i32 %51 to i64, !dbg !188
  %arrayidx90 = getelementptr inbounds i8, ptr %50, i64 %idxprom89, !dbg !188
  %52 = load i8, ptr %arrayidx90, align 1, !dbg !188
  %conv91 = sext i8 %52 to i32, !dbg !190
  %or = or i32 %conv91, 32, !dbg !191
  %sub92 = sub i32 %or, 97, !dbg !192
  %cmp93 = icmp ult i32 %sub92, 6, !dbg !193
  br i1 %cmp93, label %cond.true95, label %cond.false102, !dbg !194

cond.true95:                                      ; preds = %cond.false
  %53 = load ptr, ptr %s.addr, align 8, !dbg !195
  %54 = load i32, ptr %j, align 4, !dbg !196
  %idxprom96 = sext i32 %54 to i64, !dbg !195
  %arrayidx97 = getelementptr inbounds i8, ptr %53, i64 %idxprom96, !dbg !195
  %55 = load i8, ptr %arrayidx97, align 1, !dbg !195
  %conv98 = sext i8 %55 to i32, !dbg !197
  %or99 = or i32 %conv98, 32, !dbg !198
  %sub100 = sub i32 %or99, 97, !dbg !199
  %add101 = add i32 %sub100, 10, !dbg !200
  br label %cond.end, !dbg !194

cond.false102:                                    ; preds = %cond.false
  br label %cond.end, !dbg !194

cond.end:                                         ; preds = %cond.false102, %cond.true95
  %cond = phi i32 [ %add101, %cond.true95 ], [ -1, %cond.false102 ], !dbg !194
  br label %cond.end103, !dbg !183

cond.end103:                                      ; preds = %cond.end, %cond.true
  %cond104 = phi i32 [ %sub88, %cond.true ], [ %cond, %cond.end ], !dbg !183
  store i32 %cond104, ptr %d, align 4, !dbg !201
  %cmp105 = icmp sge i32 %cond104, 0, !dbg !202
  br label %land.end107

land.end107:                                      ; preds = %cond.end103, %for.cond75
  %56 = phi i1 [ false, %for.cond75 ], [ %cmp105, %cond.end103 ], !dbg !203
  br i1 %56, label %for.body108, label %for.end113, !dbg !204

for.body108:                                      ; preds = %land.end107
  %57 = load i32, ptr %v, align 4, !dbg !205
  %mul109 = mul nsw i32 16, %57, !dbg !206
  %58 = load i32, ptr %d, align 4, !dbg !207
  %add110 = add nsw i32 %mul109, %58, !dbg !208
  store i32 %add110, ptr %v, align 4, !dbg !209
  br label %for.inc111, !dbg !210

for.inc111:                                       ; preds = %for.body108
  %59 = load i32, ptr %j, align 4, !dbg !211
  %inc112 = add nsw i32 %59, 1, !dbg !211
  store i32 %inc112, ptr %j, align 4, !dbg !211
  br label %for.cond75, !dbg !212, !llvm.loop !213

for.end113:                                       ; preds = %land.end107
  %60 = load i32, ptr %j, align 4, !dbg !215
  %cmp114 = icmp eq i32 %60, 0, !dbg !217
  br i1 %cmp114, label %if.then116, label %if.end117, !dbg !217

if.then116:                                       ; preds = %for.end113
  store i32 0, ptr %retval, align 4, !dbg !218
  br label %return, !dbg !218

if.end117:                                        ; preds = %for.end113
  %61 = load i32, ptr %v, align 4, !dbg !219
  %conv118 = trunc i32 %61 to i16, !dbg !219
  %62 = load i32, ptr %i, align 4, !dbg !220
  %idxprom119 = sext i32 %62 to i64, !dbg !221
  %arrayidx120 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom119, !dbg !221
  store i16 %conv118, ptr %arrayidx120, align 2, !dbg !222
  %63 = load ptr, ptr %s.addr, align 8, !dbg !223
  %64 = load i32, ptr %j, align 4, !dbg !225
  %idxprom121 = sext i32 %64 to i64, !dbg !223
  %arrayidx122 = getelementptr inbounds i8, ptr %63, i64 %idxprom121, !dbg !223
  %65 = load i8, ptr %arrayidx122, align 1, !dbg !223
  %tobool123 = icmp ne i8 %65, 0, !dbg !223
  br i1 %tobool123, label %if.end131, label %land.lhs.true124, !dbg !226

land.lhs.true124:                                 ; preds = %if.end117
  %66 = load i32, ptr %brk, align 4, !dbg !227
  %cmp125 = icmp sge i32 %66, 0, !dbg !228
  br i1 %cmp125, label %if.then130, label %lor.lhs.false127, !dbg !229

lor.lhs.false127:                                 ; preds = %land.lhs.true124
  %67 = load i32, ptr %i, align 4, !dbg !230
  %cmp128 = icmp eq i32 %67, 7, !dbg !231
  br i1 %cmp128, label %if.then130, label %if.end131, !dbg !226

if.then130:                                       ; preds = %lor.lhs.false127, %land.lhs.true124
  br label %for.end162, !dbg !232

if.end131:                                        ; preds = %lor.lhs.false127, %if.end117
  %68 = load i32, ptr %i, align 4, !dbg !233
  %cmp132 = icmp eq i32 %68, 7, !dbg !235
  br i1 %cmp132, label %if.then134, label %if.end135, !dbg !235

if.then134:                                       ; preds = %if.end131
  store i32 0, ptr %retval, align 4, !dbg !236
  br label %return, !dbg !236

if.end135:                                        ; preds = %if.end131
  %69 = load ptr, ptr %s.addr, align 8, !dbg !237
  %70 = load i32, ptr %j, align 4, !dbg !239
  %idxprom136 = sext i32 %70 to i64, !dbg !237
  %arrayidx137 = getelementptr inbounds i8, ptr %69, i64 %idxprom136, !dbg !237
  %71 = load i8, ptr %arrayidx137, align 1, !dbg !237
  %conv138 = sext i8 %71 to i32, !dbg !237
  %cmp139 = icmp ne i32 %conv138, 58, !dbg !240
  br i1 %cmp139, label %if.then141, label %if.end156, !dbg !240

if.then141:                                       ; preds = %if.end135
  %72 = load ptr, ptr %s.addr, align 8, !dbg !241
  %73 = load i32, ptr %j, align 4, !dbg !244
  %idxprom142 = sext i32 %73 to i64, !dbg !241
  %arrayidx143 = getelementptr inbounds i8, ptr %72, i64 %idxprom142, !dbg !241
  %74 = load i8, ptr %arrayidx143, align 1, !dbg !241
  %conv144 = sext i8 %74 to i32, !dbg !241
  %cmp145 = icmp ne i32 %conv144, 46, !dbg !245
  br i1 %cmp145, label %if.then153, label %lor.lhs.false147, !dbg !246

lor.lhs.false147:                                 ; preds = %if.then141
  %75 = load i32, ptr %i, align 4, !dbg !247
  %cmp148 = icmp slt i32 %75, 6, !dbg !248
  br i1 %cmp148, label %land.lhs.true150, label %if.end154, !dbg !249

land.lhs.true150:                                 ; preds = %lor.lhs.false147
  %76 = load i32, ptr %brk, align 4, !dbg !250
  %cmp151 = icmp slt i32 %76, 0, !dbg !251
  br i1 %cmp151, label %if.then153, label %if.end154, !dbg !246

if.then153:                                       ; preds = %land.lhs.true150, %if.then141
  store i32 0, ptr %retval, align 4, !dbg !252
  br label %return, !dbg !252

if.end154:                                        ; preds = %land.lhs.true150, %lor.lhs.false147
  store i32 1, ptr %need_v4, align 4, !dbg !253
  %77 = load i32, ptr %i, align 4, !dbg !254
  %inc155 = add nsw i32 %77, 1, !dbg !254
  store i32 %inc155, ptr %i, align 4, !dbg !254
  br label %for.end162, !dbg !255

if.end156:                                        ; preds = %if.end135
  %78 = load i32, ptr %j, align 4, !dbg !256
  %add157 = add nsw i32 %78, 1, !dbg !257
  %79 = load ptr, ptr %s.addr, align 8, !dbg !258
  %idx.ext158 = sext i32 %add157 to i64, !dbg !258
  %add.ptr159 = getelementptr inbounds i8, ptr %79, i64 %idx.ext158, !dbg !258
  store ptr %add.ptr159, ptr %s.addr, align 8, !dbg !258
  br label %for.inc160, !dbg !259

for.inc160:                                       ; preds = %if.end156, %if.end73
  %80 = load i32, ptr %i, align 4, !dbg !260
  %inc161 = add nsw i32 %80, 1, !dbg !260
  store i32 %inc161, ptr %i, align 4, !dbg !260
  br label %for.cond59, !dbg !261, !llvm.loop !262

for.end162:                                       ; preds = %if.end154, %if.then130, %if.then72
  %81 = load i32, ptr %brk, align 4, !dbg !265
  %cmp163 = icmp sge i32 %81, 0, !dbg !267
  br i1 %cmp163, label %if.then165, label %if.end197, !dbg !267

if.then165:                                       ; preds = %for.end162
  %arraydecay = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !268
  %82 = load i32, ptr %brk, align 4, !dbg !268
  %idx.ext166 = sext i32 %82 to i64, !dbg !268
  %add.ptr167 = getelementptr inbounds i16, ptr %arraydecay, i64 %idx.ext166, !dbg !268
  %add.ptr168 = getelementptr inbounds i16, ptr %add.ptr167, i64 7, !dbg !268
  %83 = load i32, ptr %i, align 4, !dbg !268
  %idx.ext169 = sext i32 %83 to i64, !dbg !268
  %idx.neg = sub i64 0, %idx.ext169, !dbg !268
  %add.ptr170 = getelementptr inbounds i16, ptr %add.ptr168, i64 %idx.neg, !dbg !268
  %arraydecay171 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !268
  %84 = load i32, ptr %brk, align 4, !dbg !268
  %idx.ext172 = sext i32 %84 to i64, !dbg !268
  %add.ptr173 = getelementptr inbounds i16, ptr %arraydecay171, i64 %idx.ext172, !dbg !268
  %85 = load i32, ptr %i, align 4, !dbg !268
  %add174 = add nsw i32 %85, 1, !dbg !268
  %86 = load i32, ptr %brk, align 4, !dbg !268
  %sub175 = sub nsw i32 %add174, %86, !dbg !268
  %mul176 = mul nsw i32 2, %sub175, !dbg !268
  %conv177 = sext i32 %mul176 to i64, !dbg !268
  %arraydecay178 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 0, !dbg !268
  %87 = load i32, ptr %brk, align 4, !dbg !268
  %idx.ext179 = sext i32 %87 to i64, !dbg !268
  %add.ptr180 = getelementptr inbounds i16, ptr %arraydecay178, i64 %idx.ext179, !dbg !268
  %add.ptr181 = getelementptr inbounds i16, ptr %add.ptr180, i64 7, !dbg !268
  %88 = load i32, ptr %i, align 4, !dbg !268
  %idx.ext182 = sext i32 %88 to i64, !dbg !268
  %idx.neg183 = sub i64 0, %idx.ext182, !dbg !268
  %add.ptr184 = getelementptr inbounds i16, ptr %add.ptr181, i64 %idx.neg183, !dbg !268
  %89 = call i64 @llvm.objectsize.i64.p0(ptr %add.ptr184, i1 false, i1 true, i1 false), !dbg !268
  %call185 = call ptr @__memmove_chk(ptr noundef %add.ptr170, ptr noundef %add.ptr173, i64 noundef %conv177, i64 noundef %89) #6, !dbg !268
  store i32 0, ptr %j, align 4, !dbg !270
  br label %for.cond186, !dbg !272

for.cond186:                                      ; preds = %for.inc194, %if.then165
  %90 = load i32, ptr %j, align 4, !dbg !273
  %91 = load i32, ptr %i, align 4, !dbg !275
  %sub187 = sub nsw i32 7, %91, !dbg !276
  %cmp188 = icmp slt i32 %90, %sub187, !dbg !277
  br i1 %cmp188, label %for.body190, label %for.end196, !dbg !278

for.body190:                                      ; preds = %for.cond186
  %92 = load i32, ptr %brk, align 4, !dbg !279
  %93 = load i32, ptr %j, align 4, !dbg !280
  %add191 = add nsw i32 %92, %93, !dbg !281
  %idxprom192 = sext i32 %add191 to i64, !dbg !282
  %arrayidx193 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom192, !dbg !282
  store i16 0, ptr %arrayidx193, align 2, !dbg !283
  br label %for.inc194, !dbg !282

for.inc194:                                       ; preds = %for.body190
  %94 = load i32, ptr %j, align 4, !dbg !284
  %inc195 = add nsw i32 %94, 1, !dbg !284
  store i32 %inc195, ptr %j, align 4, !dbg !284
  br label %for.cond186, !dbg !285, !llvm.loop !286

for.end196:                                       ; preds = %for.cond186
  br label %if.end197, !dbg !288

if.end197:                                        ; preds = %for.end196, %for.end162
  store i32 0, ptr %j, align 4, !dbg !289
  br label %for.cond198, !dbg !291

for.cond198:                                      ; preds = %for.inc211, %if.end197
  %95 = load i32, ptr %j, align 4, !dbg !292
  %cmp199 = icmp slt i32 %95, 8, !dbg !294
  br i1 %cmp199, label %for.body201, label %for.end213, !dbg !295

for.body201:                                      ; preds = %for.cond198
  %96 = load i32, ptr %j, align 4, !dbg !296
  %idxprom202 = sext i32 %96 to i64, !dbg !298
  %arrayidx203 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom202, !dbg !298
  %97 = load i16, ptr %arrayidx203, align 2, !dbg !298
  %conv204 = zext i16 %97 to i32, !dbg !298
  %shr = ashr i32 %conv204, 8, !dbg !299
  %conv205 = trunc i32 %shr to i8, !dbg !298
  %98 = load ptr, ptr %a, align 8, !dbg !300
  %incdec.ptr206 = getelementptr inbounds nuw i8, ptr %98, i32 1, !dbg !300
  store ptr %incdec.ptr206, ptr %a, align 8, !dbg !300
  store i8 %conv205, ptr %98, align 1, !dbg !301
  %99 = load i32, ptr %j, align 4, !dbg !302
  %idxprom207 = sext i32 %99 to i64, !dbg !303
  %arrayidx208 = getelementptr inbounds [8 x i16], ptr %ip, i64 0, i64 %idxprom207, !dbg !303
  %100 = load i16, ptr %arrayidx208, align 2, !dbg !303
  %conv209 = trunc i16 %100 to i8, !dbg !303
  %101 = load ptr, ptr %a, align 8, !dbg !304
  %incdec.ptr210 = getelementptr inbounds nuw i8, ptr %101, i32 1, !dbg !304
  store ptr %incdec.ptr210, ptr %a, align 8, !dbg !304
  store i8 %conv209, ptr %101, align 1, !dbg !305
  br label %for.inc211, !dbg !306

for.inc211:                                       ; preds = %for.body201
  %102 = load i32, ptr %j, align 4, !dbg !307
  %inc212 = add nsw i32 %102, 1, !dbg !307
  store i32 %inc212, ptr %j, align 4, !dbg !307
  br label %for.cond198, !dbg !308, !llvm.loop !309

for.end213:                                       ; preds = %for.cond198
  %103 = load i32, ptr %need_v4, align 4, !dbg !311
  %tobool214 = icmp ne i32 %103, 0, !dbg !311
  br i1 %tobool214, label %land.lhs.true215, label %if.end221, !dbg !313

land.lhs.true215:                                 ; preds = %for.end213
  %104 = load ptr, ptr %s.addr, align 8, !dbg !314
  %105 = load ptr, ptr %a, align 8, !dbg !315
  %add.ptr216 = getelementptr inbounds i8, ptr %105, i64 -4, !dbg !316
  %call217 = call i32 @inet_pton(i32 noundef 2, ptr noundef %104, ptr noundef %add.ptr216), !dbg !317
  %cmp218 = icmp sle i32 %call217, 0, !dbg !318
  br i1 %cmp218, label %if.then220, label %if.end221, !dbg !313

if.then220:                                       ; preds = %land.lhs.true215
  store i32 0, ptr %retval, align 4, !dbg !319
  br label %return, !dbg !319

if.end221:                                        ; preds = %land.lhs.true215, %for.end213
  store i32 1, ptr %retval, align 4, !dbg !320
  br label %return, !dbg !320

return:                                           ; preds = %if.end221, %if.then220, %if.then153, %if.then134, %if.then116, %if.then57, %if.then46, %for.end43, %if.then38, %if.then31, %if.then19
  %106 = load i32, ptr %retval, align 4, !dbg !321
  ret i32 %106, !dbg !321
}

; Function Attrs: nounwind willreturn memory(read)
declare i32 @isdigit(i32 noundef) #1

declare ptr @__error() #2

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
!llvm.ident = !{!13}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "musl_inet_pton_v117__S2.c", directory: ".", checksumkind: CSK_MD5, checksum: "76e44ab888c3c6405faf93eff377b1a9")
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
!74 = !DILocation(line: 17, column: 31, scope: !71)
!75 = !DILocation(line: 17, column: 33, scope: !71)
!76 = !DILocation(line: 17, column: 23, scope: !71)
!77 = !DILocation(line: 0, scope: !71)
!78 = !DILocation(line: 17, column: 4, scope: !66)
!79 = !DILocation(line: 18, column: 12, scope: !71)
!80 = !DILocation(line: 18, column: 11, scope: !71)
!81 = !DILocation(line: 18, column: 16, scope: !71)
!82 = !DILocation(line: 18, column: 18, scope: !71)
!83 = !DILocation(line: 18, column: 14, scope: !71)
!84 = !DILocation(line: 18, column: 20, scope: !71)
!85 = !DILocation(line: 18, column: 7, scope: !71)
!86 = !DILocation(line: 18, column: 5, scope: !71)
!87 = !DILocation(line: 17, column: 39, scope: !71)
!88 = !DILocation(line: 17, column: 4, scope: !71)
!89 = distinct !{!89, !78, !90, !91}
!90 = !DILocation(line: 18, column: 21, scope: !66)
!91 = !{!"llvm.loop.mustprogress"}
!92 = !DILocation(line: 19, column: 8, scope: !93)
!93 = distinct !DILexicalBlock(scope: !67, file: !8, line: 19, column: 8)
!94 = !DILocation(line: 19, column: 9, scope: !93)
!95 = !DILocation(line: 19, column: 13, scope: !93)
!96 = !DILocation(line: 19, column: 17, scope: !93)
!97 = !DILocation(line: 19, column: 18, scope: !93)
!98 = !DILocation(line: 19, column: 21, scope: !93)
!99 = !DILocation(line: 19, column: 24, scope: !93)
!100 = !DILocation(line: 19, column: 28, scope: !93)
!101 = !DILocation(line: 19, column: 35, scope: !93)
!102 = !DILocation(line: 19, column: 38, scope: !93)
!103 = !DILocation(line: 19, column: 39, scope: !93)
!104 = !DILocation(line: 19, column: 45, scope: !93)
!105 = !DILocation(line: 20, column: 11, scope: !67)
!106 = !DILocation(line: 20, column: 4, scope: !67)
!107 = !DILocation(line: 20, column: 6, scope: !67)
!108 = !DILocation(line: 20, column: 9, scope: !67)
!109 = !DILocation(line: 21, column: 8, scope: !110)
!110 = distinct !DILexicalBlock(scope: !67, file: !8, line: 21, column: 8)
!111 = !DILocation(line: 21, column: 10, scope: !110)
!112 = !DILocation(line: 21, column: 12, scope: !110)
!113 = !DILocation(line: 21, column: 16, scope: !110)
!114 = !DILocation(line: 21, column: 19, scope: !110)
!115 = !DILocation(line: 21, column: 20, scope: !110)
!116 = !DILocation(line: 21, column: 25, scope: !110)
!117 = !DILocation(line: 22, column: 8, scope: !118)
!118 = distinct !DILexicalBlock(scope: !67, file: !8, line: 22, column: 8)
!119 = !DILocation(line: 22, column: 10, scope: !118)
!120 = !DILocation(line: 22, column: 12, scope: !118)
!121 = !DILocation(line: 22, column: 19, scope: !118)
!122 = !DILocation(line: 23, column: 9, scope: !67)
!123 = !DILocation(line: 23, column: 10, scope: !67)
!124 = !DILocation(line: 23, column: 6, scope: !67)
!125 = !DILocation(line: 24, column: 3, scope: !67)
!126 = !DILocation(line: 16, column: 19, scope: !62)
!127 = !DILocation(line: 16, column: 3, scope: !62)
!128 = distinct !{!128, !64, !129, !91}
!129 = !DILocation(line: 24, column: 3, scope: !58)
!130 = !DILocation(line: 25, column: 3, scope: !59)
!131 = !DILocation(line: 26, column: 13, scope: !132)
!132 = distinct !DILexicalBlock(scope: !55, file: !8, line: 26, column: 13)
!133 = !DILocation(line: 26, column: 15, scope: !132)
!134 = !DILocation(line: 27, column: 3, scope: !135)
!135 = distinct !DILexicalBlock(scope: !132, file: !8, line: 26, column: 27)
!136 = !DILocation(line: 27, column: 9, scope: !135)
!137 = !DILocation(line: 28, column: 3, scope: !135)
!138 = !DILocation(line: 31, column: 7, scope: !139)
!139 = distinct !DILexicalBlock(scope: !14, file: !8, line: 31, column: 6)
!140 = !DILocation(line: 31, column: 6, scope: !139)
!141 = !DILocation(line: 31, column: 8, scope: !139)
!142 = !DILocation(line: 31, column: 14, scope: !139)
!143 = !DILocation(line: 31, column: 18, scope: !139)
!144 = !DILocation(line: 31, column: 17, scope: !139)
!145 = !DILocation(line: 31, column: 21, scope: !139)
!146 = !DILocation(line: 31, column: 28, scope: !139)
!147 = !DILocation(line: 33, column: 8, scope: !148)
!148 = distinct !DILexicalBlock(scope: !14, file: !8, line: 33, column: 2)
!149 = !DILocation(line: 33, column: 7, scope: !148)
!150 = !DILocation(line: 34, column: 7, scope: !151)
!151 = distinct !DILexicalBlock(scope: !152, file: !8, line: 34, column: 7)
!152 = distinct !DILexicalBlock(scope: !153, file: !8, line: 33, column: 19)
!153 = distinct !DILexicalBlock(scope: !148, file: !8, line: 33, column: 2)
!154 = !DILocation(line: 34, column: 11, scope: !151)
!155 = !DILocation(line: 34, column: 17, scope: !151)
!156 = !DILocation(line: 34, column: 20, scope: !151)
!157 = !DILocation(line: 34, column: 23, scope: !151)
!158 = !DILocation(line: 35, column: 8, scope: !159)
!159 = distinct !DILexicalBlock(scope: !151, file: !8, line: 34, column: 27)
!160 = !DILocation(line: 35, column: 7, scope: !159)
!161 = !DILocation(line: 36, column: 7, scope: !159)
!162 = !DILocation(line: 36, column: 4, scope: !159)
!163 = !DILocation(line: 36, column: 9, scope: !159)
!164 = !DILocation(line: 37, column: 10, scope: !165)
!165 = distinct !DILexicalBlock(scope: !159, file: !8, line: 37, column: 8)
!166 = !DILocation(line: 37, column: 9, scope: !165)
!167 = !DILocation(line: 37, column: 8, scope: !165)
!168 = !DILocation(line: 37, column: 15, scope: !165)
!169 = !DILocation(line: 38, column: 4, scope: !159)
!170 = !DILocation(line: 40, column: 11, scope: !171)
!171 = distinct !DILexicalBlock(scope: !152, file: !8, line: 40, column: 3)
!172 = !DILocation(line: 40, column: 9, scope: !171)
!173 = !DILocation(line: 40, column: 8, scope: !171)
!174 = !DILocation(line: 40, column: 15, scope: !175)
!175 = distinct !DILexicalBlock(scope: !171, file: !8, line: 40, column: 3)
!176 = !DILocation(line: 40, column: 16, scope: !175)
!177 = !DILocation(line: 40, column: 19, scope: !175)
!178 = !DILocation(line: 40, column: 37, scope: !175)
!179 = !DILocation(line: 40, column: 39, scope: !175)
!180 = !DILocation(line: 40, column: 27, scope: !175)
!181 = !DILocation(line: 40, column: 41, scope: !175)
!182 = !DILocation(line: 40, column: 45, scope: !175)
!183 = !DILocation(line: 40, column: 26, scope: !175)
!184 = !DILocation(line: 40, column: 68, scope: !175)
!185 = !DILocation(line: 40, column: 70, scope: !175)
!186 = !DILocation(line: 40, column: 58, scope: !175)
!187 = !DILocation(line: 40, column: 72, scope: !175)
!188 = !DILocation(line: 40, column: 93, scope: !175)
!189 = !DILocation(line: 40, column: 95, scope: !175)
!190 = !DILocation(line: 40, column: 83, scope: !175)
!191 = !DILocation(line: 40, column: 97, scope: !175)
!192 = !DILocation(line: 40, column: 101, scope: !175)
!193 = !DILocation(line: 40, column: 105, scope: !175)
!194 = !DILocation(line: 40, column: 81, scope: !175)
!195 = !DILocation(line: 40, column: 128, scope: !175)
!196 = !DILocation(line: 40, column: 130, scope: !175)
!197 = !DILocation(line: 40, column: 118, scope: !175)
!198 = !DILocation(line: 40, column: 132, scope: !175)
!199 = !DILocation(line: 40, column: 136, scope: !175)
!200 = !DILocation(line: 40, column: 140, scope: !175)
!201 = !DILocation(line: 40, column: 24, scope: !175)
!202 = !DILocation(line: 40, column: 152, scope: !175)
!203 = !DILocation(line: 0, scope: !175)
!204 = !DILocation(line: 40, column: 3, scope: !171)
!205 = !DILocation(line: 41, column: 9, scope: !175)
!206 = !DILocation(line: 41, column: 8, scope: !175)
!207 = !DILocation(line: 41, column: 11, scope: !175)
!208 = !DILocation(line: 41, column: 10, scope: !175)
!209 = !DILocation(line: 41, column: 5, scope: !175)
!210 = !DILocation(line: 41, column: 4, scope: !175)
!211 = !DILocation(line: 40, column: 158, scope: !175)
!212 = !DILocation(line: 40, column: 3, scope: !175)
!213 = distinct !{!213, !204, !214, !91}
!214 = !DILocation(line: 41, column: 11, scope: !171)
!215 = !DILocation(line: 42, column: 7, scope: !216)
!216 = distinct !DILexicalBlock(scope: !152, file: !8, line: 42, column: 7)
!217 = !DILocation(line: 42, column: 8, scope: !216)
!218 = !DILocation(line: 42, column: 13, scope: !216)
!219 = !DILocation(line: 43, column: 11, scope: !152)
!220 = !DILocation(line: 43, column: 6, scope: !152)
!221 = !DILocation(line: 43, column: 3, scope: !152)
!222 = !DILocation(line: 43, column: 9, scope: !152)
!223 = !DILocation(line: 44, column: 8, scope: !224)
!224 = distinct !DILexicalBlock(scope: !152, file: !8, line: 44, column: 7)
!225 = !DILocation(line: 44, column: 10, scope: !224)
!226 = !DILocation(line: 44, column: 13, scope: !224)
!227 = !DILocation(line: 44, column: 17, scope: !224)
!228 = !DILocation(line: 44, column: 20, scope: !224)
!229 = !DILocation(line: 44, column: 24, scope: !224)
!230 = !DILocation(line: 44, column: 27, scope: !224)
!231 = !DILocation(line: 44, column: 28, scope: !224)
!232 = !DILocation(line: 44, column: 34, scope: !224)
!233 = !DILocation(line: 45, column: 7, scope: !234)
!234 = distinct !DILexicalBlock(scope: !152, file: !8, line: 45, column: 7)
!235 = !DILocation(line: 45, column: 8, scope: !234)
!236 = !DILocation(line: 45, column: 13, scope: !234)
!237 = !DILocation(line: 46, column: 7, scope: !238)
!238 = distinct !DILexicalBlock(scope: !152, file: !8, line: 46, column: 7)
!239 = !DILocation(line: 46, column: 9, scope: !238)
!240 = !DILocation(line: 46, column: 11, scope: !238)
!241 = !DILocation(line: 47, column: 8, scope: !242)
!242 = distinct !DILexicalBlock(scope: !243, file: !8, line: 47, column: 8)
!243 = distinct !DILexicalBlock(scope: !238, file: !8, line: 46, column: 18)
!244 = !DILocation(line: 47, column: 10, scope: !242)
!245 = !DILocation(line: 47, column: 12, scope: !242)
!246 = !DILocation(line: 47, column: 18, scope: !242)
!247 = !DILocation(line: 47, column: 22, scope: !242)
!248 = !DILocation(line: 47, column: 23, scope: !242)
!249 = !DILocation(line: 47, column: 26, scope: !242)
!250 = !DILocation(line: 47, column: 29, scope: !242)
!251 = !DILocation(line: 47, column: 32, scope: !242)
!252 = !DILocation(line: 47, column: 37, scope: !242)
!253 = !DILocation(line: 48, column: 11, scope: !243)
!254 = !DILocation(line: 49, column: 5, scope: !243)
!255 = !DILocation(line: 50, column: 4, scope: !243)
!256 = !DILocation(line: 52, column: 8, scope: !152)
!257 = !DILocation(line: 52, column: 9, scope: !152)
!258 = !DILocation(line: 52, column: 5, scope: !152)
!259 = !DILocation(line: 53, column: 2, scope: !152)
!260 = !DILocation(line: 33, column: 15, scope: !153)
!261 = !DILocation(line: 33, column: 2, scope: !153)
!262 = distinct !{!262, !263, !264}
!263 = !DILocation(line: 33, column: 2, scope: !148)
!264 = !DILocation(line: 53, column: 2, scope: !148)
!265 = !DILocation(line: 54, column: 6, scope: !266)
!266 = distinct !DILexicalBlock(scope: !14, file: !8, line: 54, column: 6)
!267 = !DILocation(line: 54, column: 9, scope: !266)
!268 = !DILocation(line: 55, column: 3, scope: !269)
!269 = distinct !DILexicalBlock(scope: !266, file: !8, line: 54, column: 14)
!270 = !DILocation(line: 56, column: 9, scope: !271)
!271 = distinct !DILexicalBlock(scope: !269, file: !8, line: 56, column: 3)
!272 = !DILocation(line: 56, column: 8, scope: !271)
!273 = !DILocation(line: 56, column: 13, scope: !274)
!274 = distinct !DILexicalBlock(scope: !271, file: !8, line: 56, column: 3)
!275 = !DILocation(line: 56, column: 17, scope: !274)
!276 = !DILocation(line: 56, column: 16, scope: !274)
!277 = !DILocation(line: 56, column: 14, scope: !274)
!278 = !DILocation(line: 56, column: 3, scope: !271)
!279 = !DILocation(line: 56, column: 28, scope: !274)
!280 = !DILocation(line: 56, column: 32, scope: !274)
!281 = !DILocation(line: 56, column: 31, scope: !274)
!282 = !DILocation(line: 56, column: 25, scope: !274)
!283 = !DILocation(line: 56, column: 35, scope: !274)
!284 = !DILocation(line: 56, column: 21, scope: !274)
!285 = !DILocation(line: 56, column: 3, scope: !274)
!286 = distinct !{!286, !278, !287, !91}
!287 = !DILocation(line: 56, column: 37, scope: !271)
!288 = !DILocation(line: 57, column: 2, scope: !269)
!289 = !DILocation(line: 58, column: 8, scope: !290)
!290 = distinct !DILexicalBlock(scope: !14, file: !8, line: 58, column: 2)
!291 = !DILocation(line: 58, column: 7, scope: !290)
!292 = !DILocation(line: 58, column: 12, scope: !293)
!293 = distinct !DILexicalBlock(scope: !290, file: !8, line: 58, column: 2)
!294 = !DILocation(line: 58, column: 13, scope: !293)
!295 = !DILocation(line: 58, column: 2, scope: !290)
!296 = !DILocation(line: 59, column: 13, scope: !297)
!297 = distinct !DILexicalBlock(scope: !293, file: !8, line: 58, column: 22)
!298 = !DILocation(line: 59, column: 10, scope: !297)
!299 = !DILocation(line: 59, column: 15, scope: !297)
!300 = !DILocation(line: 59, column: 5, scope: !297)
!301 = !DILocation(line: 59, column: 8, scope: !297)
!302 = !DILocation(line: 60, column: 13, scope: !297)
!303 = !DILocation(line: 60, column: 10, scope: !297)
!304 = !DILocation(line: 60, column: 5, scope: !297)
!305 = !DILocation(line: 60, column: 8, scope: !297)
!306 = !DILocation(line: 61, column: 2, scope: !297)
!307 = !DILocation(line: 58, column: 18, scope: !293)
!308 = !DILocation(line: 58, column: 2, scope: !293)
!309 = distinct !{!309, !295, !310, !91}
!310 = !DILocation(line: 61, column: 2, scope: !290)
!311 = !DILocation(line: 62, column: 6, scope: !312)
!312 = distinct !DILexicalBlock(scope: !14, file: !8, line: 62, column: 6)
!313 = !DILocation(line: 62, column: 14, scope: !312)
!314 = !DILocation(line: 62, column: 44, scope: !312)
!315 = !DILocation(line: 62, column: 47, scope: !312)
!316 = !DILocation(line: 62, column: 48, scope: !312)
!317 = !DILocation(line: 62, column: 17, scope: !312)
!318 = !DILocation(line: 62, column: 52, scope: !312)
!319 = !DILocation(line: 62, column: 58, scope: !312)
!320 = !DILocation(line: 63, column: 2, scope: !14)
!321 = !DILocation(line: 64, column: 1, scope: !14)
