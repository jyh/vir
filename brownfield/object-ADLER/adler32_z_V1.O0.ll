; ModuleID = 'adler32_z_V1.c'
source_filename = "adler32_z_V1.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @adler32_z(i64 noundef %adler, ptr noundef %buf, i64 noundef %len) #0 !dbg !10 {
entry:
  %retval = alloca i64, align 8
  %adler.addr = alloca i64, align 8
  %buf.addr = alloca ptr, align 8
  %len.addr = alloca i64, align 8
  %sum2 = alloca i64, align 8
  %n = alloca i32, align 4
  store i64 %adler, ptr %adler.addr, align 8
    #dbg_declare(ptr %adler.addr, !23, !DIExpression(), !24)
  store ptr %buf, ptr %buf.addr, align 8
    #dbg_declare(ptr %buf.addr, !25, !DIExpression(), !26)
  store i64 %len, ptr %len.addr, align 8
    #dbg_declare(ptr %len.addr, !27, !DIExpression(), !28)
    #dbg_declare(ptr %sum2, !29, !DIExpression(), !30)
    #dbg_declare(ptr %n, !31, !DIExpression(), !33)
  %0 = load i64, ptr %adler.addr, align 8, !dbg !34
  %shr = lshr i64 %0, 16, !dbg !35
  %and = and i64 %shr, 65535, !dbg !36
  store i64 %and, ptr %sum2, align 8, !dbg !37
  %1 = load i64, ptr %adler.addr, align 8, !dbg !38
  %and1 = and i64 %1, 65535, !dbg !38
  store i64 %and1, ptr %adler.addr, align 8, !dbg !38
  %2 = load i64, ptr %len.addr, align 8, !dbg !39
  %cmp = icmp eq i64 %2, 1, !dbg !41
  br i1 %cmp, label %if.then, label %if.end11, !dbg !41

if.then:                                          ; preds = %entry
  %3 = load ptr, ptr %buf.addr, align 8, !dbg !42
  %arrayidx = getelementptr inbounds i8, ptr %3, i64 0, !dbg !42
  %4 = load i8, ptr %arrayidx, align 1, !dbg !42
  %conv = zext i8 %4 to i64, !dbg !42
  %5 = load i64, ptr %adler.addr, align 8, !dbg !44
  %add = add i64 %5, %conv, !dbg !44
  store i64 %add, ptr %adler.addr, align 8, !dbg !44
  %6 = load i64, ptr %adler.addr, align 8, !dbg !45
  %cmp2 = icmp uge i64 %6, 65521, !dbg !47
  br i1 %cmp2, label %if.then4, label %if.end, !dbg !47

if.then4:                                         ; preds = %if.then
  %7 = load i64, ptr %adler.addr, align 8, !dbg !48
  %sub = sub i64 %7, 65521, !dbg !48
  store i64 %sub, ptr %adler.addr, align 8, !dbg !48
  br label %if.end, !dbg !49

if.end:                                           ; preds = %if.then4, %if.then
  %8 = load i64, ptr %adler.addr, align 8, !dbg !50
  %9 = load i64, ptr %sum2, align 8, !dbg !51
  %add5 = add i64 %9, %8, !dbg !51
  store i64 %add5, ptr %sum2, align 8, !dbg !51
  %10 = load i64, ptr %sum2, align 8, !dbg !52
  %cmp6 = icmp uge i64 %10, 65521, !dbg !54
  br i1 %cmp6, label %if.then8, label %if.end10, !dbg !54

if.then8:                                         ; preds = %if.end
  %11 = load i64, ptr %sum2, align 8, !dbg !55
  %sub9 = sub i64 %11, 65521, !dbg !55
  store i64 %sub9, ptr %sum2, align 8, !dbg !55
  br label %if.end10, !dbg !56

if.end10:                                         ; preds = %if.then8, %if.end
  %12 = load i64, ptr %adler.addr, align 8, !dbg !57
  %13 = load i64, ptr %sum2, align 8, !dbg !58
  %shl = shl i64 %13, 16, !dbg !59
  %or = or i64 %12, %shl, !dbg !60
  store i64 %or, ptr %retval, align 8, !dbg !61
  br label %return, !dbg !61

if.end11:                                         ; preds = %entry
  %14 = load i64, ptr %len.addr, align 8, !dbg !62
  %cmp12 = icmp ult i64 %14, 16, !dbg !64
  br i1 %cmp12, label %if.then14, label %if.end25, !dbg !64

if.then14:                                        ; preds = %if.end11
  br label %while.cond, !dbg !65

while.cond:                                       ; preds = %while.body, %if.then14
  %15 = load i64, ptr %len.addr, align 8, !dbg !67
  %dec = add i64 %15, -1, !dbg !67
  store i64 %dec, ptr %len.addr, align 8, !dbg !67
  %tobool = icmp ne i64 %15, 0, !dbg !65
  br i1 %tobool, label %while.body, label %while.end, !dbg !65

while.body:                                       ; preds = %while.cond
  %16 = load ptr, ptr %buf.addr, align 8, !dbg !68
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %16, i32 1, !dbg !68
  store ptr %incdec.ptr, ptr %buf.addr, align 8, !dbg !68
  %17 = load i8, ptr %16, align 1, !dbg !70
  %conv15 = zext i8 %17 to i64, !dbg !70
  %18 = load i64, ptr %adler.addr, align 8, !dbg !71
  %add16 = add i64 %18, %conv15, !dbg !71
  store i64 %add16, ptr %adler.addr, align 8, !dbg !71
  %19 = load i64, ptr %adler.addr, align 8, !dbg !72
  %20 = load i64, ptr %sum2, align 8, !dbg !73
  %add17 = add i64 %20, %19, !dbg !73
  store i64 %add17, ptr %sum2, align 8, !dbg !73
  br label %while.cond, !dbg !65, !llvm.loop !74

while.end:                                        ; preds = %while.cond
  %21 = load i64, ptr %adler.addr, align 8, !dbg !77
  %cmp18 = icmp uge i64 %21, 65521, !dbg !79
  br i1 %cmp18, label %if.then20, label %if.end22, !dbg !79

if.then20:                                        ; preds = %while.end
  %22 = load i64, ptr %adler.addr, align 8, !dbg !80
  %sub21 = sub i64 %22, 65521, !dbg !80
  store i64 %sub21, ptr %adler.addr, align 8, !dbg !80
  br label %if.end22, !dbg !81

if.end22:                                         ; preds = %if.then20, %while.end
  %23 = load i64, ptr %sum2, align 8, !dbg !82
  %rem = urem i64 %23, 65521, !dbg !82
  store i64 %rem, ptr %sum2, align 8, !dbg !82
  %24 = load i64, ptr %adler.addr, align 8, !dbg !83
  %25 = load i64, ptr %sum2, align 8, !dbg !84
  %shl23 = shl i64 %25, 16, !dbg !85
  %or24 = or i64 %24, %shl23, !dbg !86
  store i64 %or24, ptr %retval, align 8, !dbg !87
  br label %return, !dbg !87

if.end25:                                         ; preds = %if.end11
  br label %while.cond26, !dbg !88

while.cond26:                                     ; preds = %do.end, %if.end25
  %26 = load i64, ptr %len.addr, align 8, !dbg !89
  %cmp27 = icmp uge i64 %26, 5552, !dbg !90
  br i1 %cmp27, label %while.body29, label %while.end99, !dbg !88

while.body29:                                     ; preds = %while.cond26
  %27 = load i64, ptr %len.addr, align 8, !dbg !91
  %sub30 = sub i64 %27, 5552, !dbg !91
  store i64 %sub30, ptr %len.addr, align 8, !dbg !91
  store i32 347, ptr %n, align 4, !dbg !93
  br label %do.body, !dbg !94

do.body:                                          ; preds = %do.cond, %while.body29
  %28 = load ptr, ptr %buf.addr, align 8, !dbg !95
  %arrayidx31 = getelementptr inbounds i8, ptr %28, i64 0, !dbg !95
  %29 = load i8, ptr %arrayidx31, align 1, !dbg !95
  %conv32 = zext i8 %29 to i64, !dbg !95
  %30 = load i64, ptr %adler.addr, align 8, !dbg !95
  %add33 = add i64 %30, %conv32, !dbg !95
  store i64 %add33, ptr %adler.addr, align 8, !dbg !95
  %31 = load i64, ptr %adler.addr, align 8, !dbg !95
  %32 = load i64, ptr %sum2, align 8, !dbg !95
  %add34 = add i64 %32, %31, !dbg !95
  store i64 %add34, ptr %sum2, align 8, !dbg !95
  %33 = load ptr, ptr %buf.addr, align 8, !dbg !98
  %arrayidx35 = getelementptr inbounds i8, ptr %33, i64 1, !dbg !98
  %34 = load i8, ptr %arrayidx35, align 1, !dbg !98
  %conv36 = zext i8 %34 to i64, !dbg !98
  %35 = load i64, ptr %adler.addr, align 8, !dbg !98
  %add37 = add i64 %35, %conv36, !dbg !98
  store i64 %add37, ptr %adler.addr, align 8, !dbg !98
  %36 = load i64, ptr %adler.addr, align 8, !dbg !98
  %37 = load i64, ptr %sum2, align 8, !dbg !98
  %add38 = add i64 %37, %36, !dbg !98
  store i64 %add38, ptr %sum2, align 8, !dbg !98
  %38 = load ptr, ptr %buf.addr, align 8, !dbg !100
  %arrayidx39 = getelementptr inbounds i8, ptr %38, i64 2, !dbg !100
  %39 = load i8, ptr %arrayidx39, align 1, !dbg !100
  %conv40 = zext i8 %39 to i64, !dbg !100
  %40 = load i64, ptr %adler.addr, align 8, !dbg !100
  %add41 = add i64 %40, %conv40, !dbg !100
  store i64 %add41, ptr %adler.addr, align 8, !dbg !100
  %41 = load i64, ptr %adler.addr, align 8, !dbg !100
  %42 = load i64, ptr %sum2, align 8, !dbg !100
  %add42 = add i64 %42, %41, !dbg !100
  store i64 %add42, ptr %sum2, align 8, !dbg !100
  %43 = load ptr, ptr %buf.addr, align 8, !dbg !102
  %arrayidx43 = getelementptr inbounds i8, ptr %43, i64 3, !dbg !102
  %44 = load i8, ptr %arrayidx43, align 1, !dbg !102
  %conv44 = zext i8 %44 to i64, !dbg !102
  %45 = load i64, ptr %adler.addr, align 8, !dbg !102
  %add45 = add i64 %45, %conv44, !dbg !102
  store i64 %add45, ptr %adler.addr, align 8, !dbg !102
  %46 = load i64, ptr %adler.addr, align 8, !dbg !102
  %47 = load i64, ptr %sum2, align 8, !dbg !102
  %add46 = add i64 %47, %46, !dbg !102
  store i64 %add46, ptr %sum2, align 8, !dbg !102
  %48 = load ptr, ptr %buf.addr, align 8, !dbg !104
  %arrayidx47 = getelementptr inbounds i8, ptr %48, i64 4, !dbg !104
  %49 = load i8, ptr %arrayidx47, align 1, !dbg !104
  %conv48 = zext i8 %49 to i64, !dbg !104
  %50 = load i64, ptr %adler.addr, align 8, !dbg !104
  %add49 = add i64 %50, %conv48, !dbg !104
  store i64 %add49, ptr %adler.addr, align 8, !dbg !104
  %51 = load i64, ptr %adler.addr, align 8, !dbg !104
  %52 = load i64, ptr %sum2, align 8, !dbg !104
  %add50 = add i64 %52, %51, !dbg !104
  store i64 %add50, ptr %sum2, align 8, !dbg !104
  %53 = load ptr, ptr %buf.addr, align 8, !dbg !106
  %arrayidx51 = getelementptr inbounds i8, ptr %53, i64 5, !dbg !106
  %54 = load i8, ptr %arrayidx51, align 1, !dbg !106
  %conv52 = zext i8 %54 to i64, !dbg !106
  %55 = load i64, ptr %adler.addr, align 8, !dbg !106
  %add53 = add i64 %55, %conv52, !dbg !106
  store i64 %add53, ptr %adler.addr, align 8, !dbg !106
  %56 = load i64, ptr %adler.addr, align 8, !dbg !106
  %57 = load i64, ptr %sum2, align 8, !dbg !106
  %add54 = add i64 %57, %56, !dbg !106
  store i64 %add54, ptr %sum2, align 8, !dbg !106
  %58 = load ptr, ptr %buf.addr, align 8, !dbg !108
  %arrayidx55 = getelementptr inbounds i8, ptr %58, i64 6, !dbg !108
  %59 = load i8, ptr %arrayidx55, align 1, !dbg !108
  %conv56 = zext i8 %59 to i64, !dbg !108
  %60 = load i64, ptr %adler.addr, align 8, !dbg !108
  %add57 = add i64 %60, %conv56, !dbg !108
  store i64 %add57, ptr %adler.addr, align 8, !dbg !108
  %61 = load i64, ptr %adler.addr, align 8, !dbg !108
  %62 = load i64, ptr %sum2, align 8, !dbg !108
  %add58 = add i64 %62, %61, !dbg !108
  store i64 %add58, ptr %sum2, align 8, !dbg !108
  %63 = load ptr, ptr %buf.addr, align 8, !dbg !110
  %arrayidx59 = getelementptr inbounds i8, ptr %63, i64 7, !dbg !110
  %64 = load i8, ptr %arrayidx59, align 1, !dbg !110
  %conv60 = zext i8 %64 to i64, !dbg !110
  %65 = load i64, ptr %adler.addr, align 8, !dbg !110
  %add61 = add i64 %65, %conv60, !dbg !110
  store i64 %add61, ptr %adler.addr, align 8, !dbg !110
  %66 = load i64, ptr %adler.addr, align 8, !dbg !110
  %67 = load i64, ptr %sum2, align 8, !dbg !110
  %add62 = add i64 %67, %66, !dbg !110
  store i64 %add62, ptr %sum2, align 8, !dbg !110
  %68 = load ptr, ptr %buf.addr, align 8, !dbg !112
  %arrayidx63 = getelementptr inbounds i8, ptr %68, i64 8, !dbg !112
  %69 = load i8, ptr %arrayidx63, align 1, !dbg !112
  %conv64 = zext i8 %69 to i64, !dbg !112
  %70 = load i64, ptr %adler.addr, align 8, !dbg !112
  %add65 = add i64 %70, %conv64, !dbg !112
  store i64 %add65, ptr %adler.addr, align 8, !dbg !112
  %71 = load i64, ptr %adler.addr, align 8, !dbg !112
  %72 = load i64, ptr %sum2, align 8, !dbg !112
  %add66 = add i64 %72, %71, !dbg !112
  store i64 %add66, ptr %sum2, align 8, !dbg !112
  %73 = load ptr, ptr %buf.addr, align 8, !dbg !114
  %arrayidx67 = getelementptr inbounds i8, ptr %73, i64 9, !dbg !114
  %74 = load i8, ptr %arrayidx67, align 1, !dbg !114
  %conv68 = zext i8 %74 to i64, !dbg !114
  %75 = load i64, ptr %adler.addr, align 8, !dbg !114
  %add69 = add i64 %75, %conv68, !dbg !114
  store i64 %add69, ptr %adler.addr, align 8, !dbg !114
  %76 = load i64, ptr %adler.addr, align 8, !dbg !114
  %77 = load i64, ptr %sum2, align 8, !dbg !114
  %add70 = add i64 %77, %76, !dbg !114
  store i64 %add70, ptr %sum2, align 8, !dbg !114
  %78 = load ptr, ptr %buf.addr, align 8, !dbg !116
  %arrayidx71 = getelementptr inbounds i8, ptr %78, i64 10, !dbg !116
  %79 = load i8, ptr %arrayidx71, align 1, !dbg !116
  %conv72 = zext i8 %79 to i64, !dbg !116
  %80 = load i64, ptr %adler.addr, align 8, !dbg !116
  %add73 = add i64 %80, %conv72, !dbg !116
  store i64 %add73, ptr %adler.addr, align 8, !dbg !116
  %81 = load i64, ptr %adler.addr, align 8, !dbg !116
  %82 = load i64, ptr %sum2, align 8, !dbg !116
  %add74 = add i64 %82, %81, !dbg !116
  store i64 %add74, ptr %sum2, align 8, !dbg !116
  %83 = load ptr, ptr %buf.addr, align 8, !dbg !118
  %arrayidx75 = getelementptr inbounds i8, ptr %83, i64 11, !dbg !118
  %84 = load i8, ptr %arrayidx75, align 1, !dbg !118
  %conv76 = zext i8 %84 to i64, !dbg !118
  %85 = load i64, ptr %adler.addr, align 8, !dbg !118
  %add77 = add i64 %85, %conv76, !dbg !118
  store i64 %add77, ptr %adler.addr, align 8, !dbg !118
  %86 = load i64, ptr %adler.addr, align 8, !dbg !118
  %87 = load i64, ptr %sum2, align 8, !dbg !118
  %add78 = add i64 %87, %86, !dbg !118
  store i64 %add78, ptr %sum2, align 8, !dbg !118
  %88 = load ptr, ptr %buf.addr, align 8, !dbg !120
  %arrayidx79 = getelementptr inbounds i8, ptr %88, i64 12, !dbg !120
  %89 = load i8, ptr %arrayidx79, align 1, !dbg !120
  %conv80 = zext i8 %89 to i64, !dbg !120
  %90 = load i64, ptr %adler.addr, align 8, !dbg !120
  %add81 = add i64 %90, %conv80, !dbg !120
  store i64 %add81, ptr %adler.addr, align 8, !dbg !120
  %91 = load i64, ptr %adler.addr, align 8, !dbg !120
  %92 = load i64, ptr %sum2, align 8, !dbg !120
  %add82 = add i64 %92, %91, !dbg !120
  store i64 %add82, ptr %sum2, align 8, !dbg !120
  %93 = load ptr, ptr %buf.addr, align 8, !dbg !122
  %arrayidx83 = getelementptr inbounds i8, ptr %93, i64 13, !dbg !122
  %94 = load i8, ptr %arrayidx83, align 1, !dbg !122
  %conv84 = zext i8 %94 to i64, !dbg !122
  %95 = load i64, ptr %adler.addr, align 8, !dbg !122
  %add85 = add i64 %95, %conv84, !dbg !122
  store i64 %add85, ptr %adler.addr, align 8, !dbg !122
  %96 = load i64, ptr %adler.addr, align 8, !dbg !122
  %97 = load i64, ptr %sum2, align 8, !dbg !122
  %add86 = add i64 %97, %96, !dbg !122
  store i64 %add86, ptr %sum2, align 8, !dbg !122
  %98 = load ptr, ptr %buf.addr, align 8, !dbg !124
  %arrayidx87 = getelementptr inbounds i8, ptr %98, i64 14, !dbg !124
  %99 = load i8, ptr %arrayidx87, align 1, !dbg !124
  %conv88 = zext i8 %99 to i64, !dbg !124
  %100 = load i64, ptr %adler.addr, align 8, !dbg !124
  %add89 = add i64 %100, %conv88, !dbg !124
  store i64 %add89, ptr %adler.addr, align 8, !dbg !124
  %101 = load i64, ptr %adler.addr, align 8, !dbg !124
  %102 = load i64, ptr %sum2, align 8, !dbg !124
  %add90 = add i64 %102, %101, !dbg !124
  store i64 %add90, ptr %sum2, align 8, !dbg !124
  %103 = load ptr, ptr %buf.addr, align 8, !dbg !126
  %arrayidx91 = getelementptr inbounds i8, ptr %103, i64 15, !dbg !126
  %104 = load i8, ptr %arrayidx91, align 1, !dbg !126
  %conv92 = zext i8 %104 to i64, !dbg !126
  %105 = load i64, ptr %adler.addr, align 8, !dbg !126
  %add93 = add i64 %105, %conv92, !dbg !126
  store i64 %add93, ptr %adler.addr, align 8, !dbg !126
  %106 = load i64, ptr %adler.addr, align 8, !dbg !126
  %107 = load i64, ptr %sum2, align 8, !dbg !126
  %add94 = add i64 %107, %106, !dbg !126
  store i64 %add94, ptr %sum2, align 8, !dbg !126
  %108 = load ptr, ptr %buf.addr, align 8, !dbg !128
  %add.ptr = getelementptr inbounds i8, ptr %108, i64 16, !dbg !128
  store ptr %add.ptr, ptr %buf.addr, align 8, !dbg !128
  br label %do.cond, !dbg !129

do.cond:                                          ; preds = %do.body
  %109 = load i32, ptr %n, align 4, !dbg !130
  %dec95 = add i32 %109, -1, !dbg !130
  store i32 %dec95, ptr %n, align 4, !dbg !130
  %tobool96 = icmp ne i32 %dec95, 0, !dbg !129
  br i1 %tobool96, label %do.body, label %do.end, !dbg !129, !llvm.loop !131

do.end:                                           ; preds = %do.cond
  %110 = load i64, ptr %adler.addr, align 8, !dbg !133
  %rem97 = urem i64 %110, 65521, !dbg !133
  store i64 %rem97, ptr %adler.addr, align 8, !dbg !133
  %111 = load i64, ptr %sum2, align 8, !dbg !134
  %rem98 = urem i64 %111, 65521, !dbg !134
  store i64 %rem98, ptr %sum2, align 8, !dbg !134
  br label %while.cond26, !dbg !88, !llvm.loop !135

while.end99:                                      ; preds = %while.cond26
  %112 = load i64, ptr %len.addr, align 8, !dbg !137
  %tobool100 = icmp ne i64 %112, 0, !dbg !137
  br i1 %tobool100, label %if.then101, label %if.end184, !dbg !137

if.then101:                                       ; preds = %while.end99
  br label %while.cond102, !dbg !139

while.cond102:                                    ; preds = %while.body105, %if.then101
  %113 = load i64, ptr %len.addr, align 8, !dbg !141
  %cmp103 = icmp uge i64 %113, 16, !dbg !142
  br i1 %cmp103, label %while.body105, label %while.end172, !dbg !139

while.body105:                                    ; preds = %while.cond102
  %114 = load i64, ptr %len.addr, align 8, !dbg !143
  %sub106 = sub i64 %114, 16, !dbg !143
  store i64 %sub106, ptr %len.addr, align 8, !dbg !143
  %115 = load ptr, ptr %buf.addr, align 8, !dbg !145
  %arrayidx107 = getelementptr inbounds i8, ptr %115, i64 0, !dbg !145
  %116 = load i8, ptr %arrayidx107, align 1, !dbg !145
  %conv108 = zext i8 %116 to i64, !dbg !145
  %117 = load i64, ptr %adler.addr, align 8, !dbg !145
  %add109 = add i64 %117, %conv108, !dbg !145
  store i64 %add109, ptr %adler.addr, align 8, !dbg !145
  %118 = load i64, ptr %adler.addr, align 8, !dbg !145
  %119 = load i64, ptr %sum2, align 8, !dbg !145
  %add110 = add i64 %119, %118, !dbg !145
  store i64 %add110, ptr %sum2, align 8, !dbg !145
  %120 = load ptr, ptr %buf.addr, align 8, !dbg !147
  %arrayidx111 = getelementptr inbounds i8, ptr %120, i64 1, !dbg !147
  %121 = load i8, ptr %arrayidx111, align 1, !dbg !147
  %conv112 = zext i8 %121 to i64, !dbg !147
  %122 = load i64, ptr %adler.addr, align 8, !dbg !147
  %add113 = add i64 %122, %conv112, !dbg !147
  store i64 %add113, ptr %adler.addr, align 8, !dbg !147
  %123 = load i64, ptr %adler.addr, align 8, !dbg !147
  %124 = load i64, ptr %sum2, align 8, !dbg !147
  %add114 = add i64 %124, %123, !dbg !147
  store i64 %add114, ptr %sum2, align 8, !dbg !147
  %125 = load ptr, ptr %buf.addr, align 8, !dbg !149
  %arrayidx115 = getelementptr inbounds i8, ptr %125, i64 2, !dbg !149
  %126 = load i8, ptr %arrayidx115, align 1, !dbg !149
  %conv116 = zext i8 %126 to i64, !dbg !149
  %127 = load i64, ptr %adler.addr, align 8, !dbg !149
  %add117 = add i64 %127, %conv116, !dbg !149
  store i64 %add117, ptr %adler.addr, align 8, !dbg !149
  %128 = load i64, ptr %adler.addr, align 8, !dbg !149
  %129 = load i64, ptr %sum2, align 8, !dbg !149
  %add118 = add i64 %129, %128, !dbg !149
  store i64 %add118, ptr %sum2, align 8, !dbg !149
  %130 = load ptr, ptr %buf.addr, align 8, !dbg !151
  %arrayidx119 = getelementptr inbounds i8, ptr %130, i64 3, !dbg !151
  %131 = load i8, ptr %arrayidx119, align 1, !dbg !151
  %conv120 = zext i8 %131 to i64, !dbg !151
  %132 = load i64, ptr %adler.addr, align 8, !dbg !151
  %add121 = add i64 %132, %conv120, !dbg !151
  store i64 %add121, ptr %adler.addr, align 8, !dbg !151
  %133 = load i64, ptr %adler.addr, align 8, !dbg !151
  %134 = load i64, ptr %sum2, align 8, !dbg !151
  %add122 = add i64 %134, %133, !dbg !151
  store i64 %add122, ptr %sum2, align 8, !dbg !151
  %135 = load ptr, ptr %buf.addr, align 8, !dbg !153
  %arrayidx123 = getelementptr inbounds i8, ptr %135, i64 4, !dbg !153
  %136 = load i8, ptr %arrayidx123, align 1, !dbg !153
  %conv124 = zext i8 %136 to i64, !dbg !153
  %137 = load i64, ptr %adler.addr, align 8, !dbg !153
  %add125 = add i64 %137, %conv124, !dbg !153
  store i64 %add125, ptr %adler.addr, align 8, !dbg !153
  %138 = load i64, ptr %adler.addr, align 8, !dbg !153
  %139 = load i64, ptr %sum2, align 8, !dbg !153
  %add126 = add i64 %139, %138, !dbg !153
  store i64 %add126, ptr %sum2, align 8, !dbg !153
  %140 = load ptr, ptr %buf.addr, align 8, !dbg !155
  %arrayidx127 = getelementptr inbounds i8, ptr %140, i64 5, !dbg !155
  %141 = load i8, ptr %arrayidx127, align 1, !dbg !155
  %conv128 = zext i8 %141 to i64, !dbg !155
  %142 = load i64, ptr %adler.addr, align 8, !dbg !155
  %add129 = add i64 %142, %conv128, !dbg !155
  store i64 %add129, ptr %adler.addr, align 8, !dbg !155
  %143 = load i64, ptr %adler.addr, align 8, !dbg !155
  %144 = load i64, ptr %sum2, align 8, !dbg !155
  %add130 = add i64 %144, %143, !dbg !155
  store i64 %add130, ptr %sum2, align 8, !dbg !155
  %145 = load ptr, ptr %buf.addr, align 8, !dbg !157
  %arrayidx131 = getelementptr inbounds i8, ptr %145, i64 6, !dbg !157
  %146 = load i8, ptr %arrayidx131, align 1, !dbg !157
  %conv132 = zext i8 %146 to i64, !dbg !157
  %147 = load i64, ptr %adler.addr, align 8, !dbg !157
  %add133 = add i64 %147, %conv132, !dbg !157
  store i64 %add133, ptr %adler.addr, align 8, !dbg !157
  %148 = load i64, ptr %adler.addr, align 8, !dbg !157
  %149 = load i64, ptr %sum2, align 8, !dbg !157
  %add134 = add i64 %149, %148, !dbg !157
  store i64 %add134, ptr %sum2, align 8, !dbg !157
  %150 = load ptr, ptr %buf.addr, align 8, !dbg !159
  %arrayidx135 = getelementptr inbounds i8, ptr %150, i64 7, !dbg !159
  %151 = load i8, ptr %arrayidx135, align 1, !dbg !159
  %conv136 = zext i8 %151 to i64, !dbg !159
  %152 = load i64, ptr %adler.addr, align 8, !dbg !159
  %add137 = add i64 %152, %conv136, !dbg !159
  store i64 %add137, ptr %adler.addr, align 8, !dbg !159
  %153 = load i64, ptr %adler.addr, align 8, !dbg !159
  %154 = load i64, ptr %sum2, align 8, !dbg !159
  %add138 = add i64 %154, %153, !dbg !159
  store i64 %add138, ptr %sum2, align 8, !dbg !159
  %155 = load ptr, ptr %buf.addr, align 8, !dbg !161
  %arrayidx139 = getelementptr inbounds i8, ptr %155, i64 8, !dbg !161
  %156 = load i8, ptr %arrayidx139, align 1, !dbg !161
  %conv140 = zext i8 %156 to i64, !dbg !161
  %157 = load i64, ptr %adler.addr, align 8, !dbg !161
  %add141 = add i64 %157, %conv140, !dbg !161
  store i64 %add141, ptr %adler.addr, align 8, !dbg !161
  %158 = load i64, ptr %adler.addr, align 8, !dbg !161
  %159 = load i64, ptr %sum2, align 8, !dbg !161
  %add142 = add i64 %159, %158, !dbg !161
  store i64 %add142, ptr %sum2, align 8, !dbg !161
  %160 = load ptr, ptr %buf.addr, align 8, !dbg !163
  %arrayidx143 = getelementptr inbounds i8, ptr %160, i64 9, !dbg !163
  %161 = load i8, ptr %arrayidx143, align 1, !dbg !163
  %conv144 = zext i8 %161 to i64, !dbg !163
  %162 = load i64, ptr %adler.addr, align 8, !dbg !163
  %add145 = add i64 %162, %conv144, !dbg !163
  store i64 %add145, ptr %adler.addr, align 8, !dbg !163
  %163 = load i64, ptr %adler.addr, align 8, !dbg !163
  %164 = load i64, ptr %sum2, align 8, !dbg !163
  %add146 = add i64 %164, %163, !dbg !163
  store i64 %add146, ptr %sum2, align 8, !dbg !163
  %165 = load ptr, ptr %buf.addr, align 8, !dbg !165
  %arrayidx147 = getelementptr inbounds i8, ptr %165, i64 10, !dbg !165
  %166 = load i8, ptr %arrayidx147, align 1, !dbg !165
  %conv148 = zext i8 %166 to i64, !dbg !165
  %167 = load i64, ptr %adler.addr, align 8, !dbg !165
  %add149 = add i64 %167, %conv148, !dbg !165
  store i64 %add149, ptr %adler.addr, align 8, !dbg !165
  %168 = load i64, ptr %adler.addr, align 8, !dbg !165
  %169 = load i64, ptr %sum2, align 8, !dbg !165
  %add150 = add i64 %169, %168, !dbg !165
  store i64 %add150, ptr %sum2, align 8, !dbg !165
  %170 = load ptr, ptr %buf.addr, align 8, !dbg !167
  %arrayidx151 = getelementptr inbounds i8, ptr %170, i64 11, !dbg !167
  %171 = load i8, ptr %arrayidx151, align 1, !dbg !167
  %conv152 = zext i8 %171 to i64, !dbg !167
  %172 = load i64, ptr %adler.addr, align 8, !dbg !167
  %add153 = add i64 %172, %conv152, !dbg !167
  store i64 %add153, ptr %adler.addr, align 8, !dbg !167
  %173 = load i64, ptr %adler.addr, align 8, !dbg !167
  %174 = load i64, ptr %sum2, align 8, !dbg !167
  %add154 = add i64 %174, %173, !dbg !167
  store i64 %add154, ptr %sum2, align 8, !dbg !167
  %175 = load ptr, ptr %buf.addr, align 8, !dbg !169
  %arrayidx155 = getelementptr inbounds i8, ptr %175, i64 12, !dbg !169
  %176 = load i8, ptr %arrayidx155, align 1, !dbg !169
  %conv156 = zext i8 %176 to i64, !dbg !169
  %177 = load i64, ptr %adler.addr, align 8, !dbg !169
  %add157 = add i64 %177, %conv156, !dbg !169
  store i64 %add157, ptr %adler.addr, align 8, !dbg !169
  %178 = load i64, ptr %adler.addr, align 8, !dbg !169
  %179 = load i64, ptr %sum2, align 8, !dbg !169
  %add158 = add i64 %179, %178, !dbg !169
  store i64 %add158, ptr %sum2, align 8, !dbg !169
  %180 = load ptr, ptr %buf.addr, align 8, !dbg !171
  %arrayidx159 = getelementptr inbounds i8, ptr %180, i64 13, !dbg !171
  %181 = load i8, ptr %arrayidx159, align 1, !dbg !171
  %conv160 = zext i8 %181 to i64, !dbg !171
  %182 = load i64, ptr %adler.addr, align 8, !dbg !171
  %add161 = add i64 %182, %conv160, !dbg !171
  store i64 %add161, ptr %adler.addr, align 8, !dbg !171
  %183 = load i64, ptr %adler.addr, align 8, !dbg !171
  %184 = load i64, ptr %sum2, align 8, !dbg !171
  %add162 = add i64 %184, %183, !dbg !171
  store i64 %add162, ptr %sum2, align 8, !dbg !171
  %185 = load ptr, ptr %buf.addr, align 8, !dbg !173
  %arrayidx163 = getelementptr inbounds i8, ptr %185, i64 14, !dbg !173
  %186 = load i8, ptr %arrayidx163, align 1, !dbg !173
  %conv164 = zext i8 %186 to i64, !dbg !173
  %187 = load i64, ptr %adler.addr, align 8, !dbg !173
  %add165 = add i64 %187, %conv164, !dbg !173
  store i64 %add165, ptr %adler.addr, align 8, !dbg !173
  %188 = load i64, ptr %adler.addr, align 8, !dbg !173
  %189 = load i64, ptr %sum2, align 8, !dbg !173
  %add166 = add i64 %189, %188, !dbg !173
  store i64 %add166, ptr %sum2, align 8, !dbg !173
  %190 = load ptr, ptr %buf.addr, align 8, !dbg !175
  %arrayidx167 = getelementptr inbounds i8, ptr %190, i64 15, !dbg !175
  %191 = load i8, ptr %arrayidx167, align 1, !dbg !175
  %conv168 = zext i8 %191 to i64, !dbg !175
  %192 = load i64, ptr %adler.addr, align 8, !dbg !175
  %add169 = add i64 %192, %conv168, !dbg !175
  store i64 %add169, ptr %adler.addr, align 8, !dbg !175
  %193 = load i64, ptr %adler.addr, align 8, !dbg !175
  %194 = load i64, ptr %sum2, align 8, !dbg !175
  %add170 = add i64 %194, %193, !dbg !175
  store i64 %add170, ptr %sum2, align 8, !dbg !175
  %195 = load ptr, ptr %buf.addr, align 8, !dbg !177
  %add.ptr171 = getelementptr inbounds i8, ptr %195, i64 16, !dbg !177
  store ptr %add.ptr171, ptr %buf.addr, align 8, !dbg !177
  br label %while.cond102, !dbg !139, !llvm.loop !178

while.end172:                                     ; preds = %while.cond102
  br label %while.cond173, !dbg !180

while.cond173:                                    ; preds = %while.body176, %while.end172
  %196 = load i64, ptr %len.addr, align 8, !dbg !181
  %dec174 = add i64 %196, -1, !dbg !181
  store i64 %dec174, ptr %len.addr, align 8, !dbg !181
  %tobool175 = icmp ne i64 %196, 0, !dbg !180
  br i1 %tobool175, label %while.body176, label %while.end181, !dbg !180

while.body176:                                    ; preds = %while.cond173
  %197 = load ptr, ptr %buf.addr, align 8, !dbg !182
  %incdec.ptr177 = getelementptr inbounds nuw i8, ptr %197, i32 1, !dbg !182
  store ptr %incdec.ptr177, ptr %buf.addr, align 8, !dbg !182
  %198 = load i8, ptr %197, align 1, !dbg !184
  %conv178 = zext i8 %198 to i64, !dbg !184
  %199 = load i64, ptr %adler.addr, align 8, !dbg !185
  %add179 = add i64 %199, %conv178, !dbg !185
  store i64 %add179, ptr %adler.addr, align 8, !dbg !185
  %200 = load i64, ptr %adler.addr, align 8, !dbg !186
  %201 = load i64, ptr %sum2, align 8, !dbg !187
  %add180 = add i64 %201, %200, !dbg !187
  store i64 %add180, ptr %sum2, align 8, !dbg !187
  br label %while.cond173, !dbg !180, !llvm.loop !188

while.end181:                                     ; preds = %while.cond173
  %202 = load i64, ptr %adler.addr, align 8, !dbg !190
  %rem182 = urem i64 %202, 65521, !dbg !190
  store i64 %rem182, ptr %adler.addr, align 8, !dbg !190
  %203 = load i64, ptr %sum2, align 8, !dbg !191
  %rem183 = urem i64 %203, 65521, !dbg !191
  store i64 %rem183, ptr %sum2, align 8, !dbg !191
  br label %if.end184, !dbg !192

if.end184:                                        ; preds = %while.end181, %while.end99
  %204 = load i64, ptr %adler.addr, align 8, !dbg !193
  %205 = load i64, ptr %sum2, align 8, !dbg !194
  %shl185 = shl i64 %205, 16, !dbg !195
  %or186 = or i64 %204, %shl185, !dbg !196
  store i64 %or186, ptr %retval, align 8, !dbg !197
  br label %return, !dbg !197

return:                                           ; preds = %if.end184, %if.end22, %if.end10
  %206 = load i64, ptr %retval, align 8, !dbg !198
  ret i64 %206, !dbg !198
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
!8 = !DIFile(filename: "adler32_z_V1.c", directory: ".", checksumkind: CSK_MD5, checksum: "690735c723e79a74083e59f8a7b128aa")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "adler32_z", scope: !8, file: !8, line: 25, type: !11, scopeLine: 25, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !22)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !15, !19}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "uLong", file: !8, line: 6, baseType: !14)
!14 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !17)
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "Bytef", file: !8, line: 7, baseType: !18)
!18 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!19 = !DIDerivedType(tag: DW_TAG_typedef, name: "z_size_t", file: !8, line: 8, baseType: !20)
!20 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !21, line: 18, baseType: !14)
!21 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!22 = !{}
!23 = !DILocalVariable(name: "adler", arg: 1, scope: !10, file: !8, line: 25, type: !13)
!24 = !DILocation(line: 25, column: 31, scope: !10)
!25 = !DILocalVariable(name: "buf", arg: 2, scope: !10, file: !8, line: 25, type: !15)
!26 = !DILocation(line: 25, column: 51, scope: !10)
!27 = !DILocalVariable(name: "len", arg: 3, scope: !10, file: !8, line: 25, type: !19)
!28 = !DILocation(line: 25, column: 65, scope: !10)
!29 = !DILocalVariable(name: "sum2", scope: !10, file: !8, line: 26, type: !14)
!30 = !DILocation(line: 26, column: 19, scope: !10)
!31 = !DILocalVariable(name: "n", scope: !10, file: !8, line: 27, type: !32)
!32 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!33 = !DILocation(line: 27, column: 14, scope: !10)
!34 = !DILocation(line: 30, column: 13, scope: !10)
!35 = !DILocation(line: 30, column: 19, scope: !10)
!36 = !DILocation(line: 30, column: 26, scope: !10)
!37 = !DILocation(line: 30, column: 10, scope: !10)
!38 = !DILocation(line: 31, column: 11, scope: !10)
!39 = !DILocation(line: 34, column: 9, scope: !40)
!40 = distinct !DILexicalBlock(scope: !10, file: !8, line: 34, column: 9)
!41 = !DILocation(line: 34, column: 13, scope: !40)
!42 = !DILocation(line: 35, column: 18, scope: !43)
!43 = distinct !DILexicalBlock(scope: !40, file: !8, line: 34, column: 19)
!44 = !DILocation(line: 35, column: 15, scope: !43)
!45 = !DILocation(line: 36, column: 13, scope: !46)
!46 = distinct !DILexicalBlock(scope: !43, file: !8, line: 36, column: 13)
!47 = !DILocation(line: 36, column: 19, scope: !46)
!48 = !DILocation(line: 37, column: 19, scope: !46)
!49 = !DILocation(line: 37, column: 13, scope: !46)
!50 = !DILocation(line: 38, column: 17, scope: !43)
!51 = !DILocation(line: 38, column: 14, scope: !43)
!52 = !DILocation(line: 39, column: 13, scope: !53)
!53 = distinct !DILexicalBlock(scope: !43, file: !8, line: 39, column: 13)
!54 = !DILocation(line: 39, column: 18, scope: !53)
!55 = !DILocation(line: 40, column: 18, scope: !53)
!56 = !DILocation(line: 40, column: 13, scope: !53)
!57 = !DILocation(line: 41, column: 16, scope: !43)
!58 = !DILocation(line: 41, column: 25, scope: !43)
!59 = !DILocation(line: 41, column: 30, scope: !43)
!60 = !DILocation(line: 41, column: 22, scope: !43)
!61 = !DILocation(line: 41, column: 9, scope: !43)
!62 = !DILocation(line: 47, column: 9, scope: !63)
!63 = distinct !DILexicalBlock(scope: !10, file: !8, line: 47, column: 9)
!64 = !DILocation(line: 47, column: 13, scope: !63)
!65 = !DILocation(line: 48, column: 9, scope: !66)
!66 = distinct !DILexicalBlock(scope: !63, file: !8, line: 47, column: 19)
!67 = !DILocation(line: 48, column: 19, scope: !66)
!68 = !DILocation(line: 49, column: 26, scope: !69)
!69 = distinct !DILexicalBlock(scope: !66, file: !8, line: 48, column: 23)
!70 = !DILocation(line: 49, column: 22, scope: !69)
!71 = !DILocation(line: 49, column: 19, scope: !69)
!72 = !DILocation(line: 50, column: 21, scope: !69)
!73 = !DILocation(line: 50, column: 18, scope: !69)
!74 = distinct !{!74, !65, !75, !76}
!75 = !DILocation(line: 51, column: 9, scope: !66)
!76 = !{!"llvm.loop.mustprogress"}
!77 = !DILocation(line: 52, column: 13, scope: !78)
!78 = distinct !DILexicalBlock(scope: !66, file: !8, line: 52, column: 13)
!79 = !DILocation(line: 52, column: 19, scope: !78)
!80 = !DILocation(line: 53, column: 19, scope: !78)
!81 = !DILocation(line: 53, column: 13, scope: !78)
!82 = !DILocation(line: 54, column: 9, scope: !66)
!83 = !DILocation(line: 55, column: 16, scope: !66)
!84 = !DILocation(line: 55, column: 25, scope: !66)
!85 = !DILocation(line: 55, column: 30, scope: !66)
!86 = !DILocation(line: 55, column: 22, scope: !66)
!87 = !DILocation(line: 55, column: 9, scope: !66)
!88 = !DILocation(line: 59, column: 5, scope: !10)
!89 = !DILocation(line: 59, column: 12, scope: !10)
!90 = !DILocation(line: 59, column: 16, scope: !10)
!91 = !DILocation(line: 60, column: 13, scope: !92)
!92 = distinct !DILexicalBlock(scope: !10, file: !8, line: 59, column: 25)
!93 = !DILocation(line: 61, column: 11, scope: !92)
!94 = !DILocation(line: 62, column: 9, scope: !92)
!95 = !DILocation(line: 63, column: 13, scope: !96)
!96 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!97 = distinct !DILexicalBlock(scope: !92, file: !8, line: 62, column: 12)
!98 = !DILocation(line: 63, column: 13, scope: !99)
!99 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!100 = !DILocation(line: 63, column: 13, scope: !101)
!101 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!102 = !DILocation(line: 63, column: 13, scope: !103)
!103 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!104 = !DILocation(line: 63, column: 13, scope: !105)
!105 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!106 = !DILocation(line: 63, column: 13, scope: !107)
!107 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!108 = !DILocation(line: 63, column: 13, scope: !109)
!109 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!110 = !DILocation(line: 63, column: 13, scope: !111)
!111 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!112 = !DILocation(line: 63, column: 13, scope: !113)
!113 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!114 = !DILocation(line: 63, column: 13, scope: !115)
!115 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!116 = !DILocation(line: 63, column: 13, scope: !117)
!117 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!118 = !DILocation(line: 63, column: 13, scope: !119)
!119 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!120 = !DILocation(line: 63, column: 13, scope: !121)
!121 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!122 = !DILocation(line: 63, column: 13, scope: !123)
!123 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!124 = !DILocation(line: 63, column: 13, scope: !125)
!125 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!126 = !DILocation(line: 63, column: 13, scope: !127)
!127 = distinct !DILexicalBlock(scope: !97, file: !8, line: 63, column: 13)
!128 = !DILocation(line: 64, column: 17, scope: !97)
!129 = !DILocation(line: 65, column: 9, scope: !97)
!130 = !DILocation(line: 65, column: 18, scope: !92)
!131 = distinct !{!131, !94, !132, !76}
!132 = !DILocation(line: 65, column: 21, scope: !92)
!133 = !DILocation(line: 66, column: 9, scope: !92)
!134 = !DILocation(line: 67, column: 9, scope: !92)
!135 = distinct !{!135, !88, !136, !76}
!136 = !DILocation(line: 68, column: 5, scope: !10)
!137 = !DILocation(line: 71, column: 9, scope: !138)
!138 = distinct !DILexicalBlock(scope: !10, file: !8, line: 71, column: 9)
!139 = !DILocation(line: 72, column: 9, scope: !140)
!140 = distinct !DILexicalBlock(scope: !138, file: !8, line: 71, column: 14)
!141 = !DILocation(line: 72, column: 16, scope: !140)
!142 = !DILocation(line: 72, column: 20, scope: !140)
!143 = !DILocation(line: 73, column: 17, scope: !144)
!144 = distinct !DILexicalBlock(scope: !140, file: !8, line: 72, column: 27)
!145 = !DILocation(line: 74, column: 13, scope: !146)
!146 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!147 = !DILocation(line: 74, column: 13, scope: !148)
!148 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!149 = !DILocation(line: 74, column: 13, scope: !150)
!150 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!151 = !DILocation(line: 74, column: 13, scope: !152)
!152 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!153 = !DILocation(line: 74, column: 13, scope: !154)
!154 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!155 = !DILocation(line: 74, column: 13, scope: !156)
!156 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!157 = !DILocation(line: 74, column: 13, scope: !158)
!158 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!159 = !DILocation(line: 74, column: 13, scope: !160)
!160 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!161 = !DILocation(line: 74, column: 13, scope: !162)
!162 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!163 = !DILocation(line: 74, column: 13, scope: !164)
!164 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!165 = !DILocation(line: 74, column: 13, scope: !166)
!166 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!167 = !DILocation(line: 74, column: 13, scope: !168)
!168 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!169 = !DILocation(line: 74, column: 13, scope: !170)
!170 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!171 = !DILocation(line: 74, column: 13, scope: !172)
!172 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!173 = !DILocation(line: 74, column: 13, scope: !174)
!174 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!175 = !DILocation(line: 74, column: 13, scope: !176)
!176 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 13)
!177 = !DILocation(line: 75, column: 17, scope: !144)
!178 = distinct !{!178, !139, !179, !76}
!179 = !DILocation(line: 76, column: 9, scope: !140)
!180 = !DILocation(line: 77, column: 9, scope: !140)
!181 = !DILocation(line: 77, column: 19, scope: !140)
!182 = !DILocation(line: 78, column: 26, scope: !183)
!183 = distinct !DILexicalBlock(scope: !140, file: !8, line: 77, column: 23)
!184 = !DILocation(line: 78, column: 22, scope: !183)
!185 = !DILocation(line: 78, column: 19, scope: !183)
!186 = !DILocation(line: 79, column: 21, scope: !183)
!187 = !DILocation(line: 79, column: 18, scope: !183)
!188 = distinct !{!188, !180, !189, !76}
!189 = !DILocation(line: 80, column: 9, scope: !140)
!190 = !DILocation(line: 81, column: 9, scope: !140)
!191 = !DILocation(line: 82, column: 9, scope: !140)
!192 = !DILocation(line: 83, column: 5, scope: !140)
!193 = !DILocation(line: 86, column: 12, scope: !10)
!194 = !DILocation(line: 86, column: 21, scope: !10)
!195 = !DILocation(line: 86, column: 26, scope: !10)
!196 = !DILocation(line: 86, column: 18, scope: !10)
!197 = !DILocation(line: 86, column: 5, scope: !10)
!198 = !DILocation(line: 87, column: 1, scope: !10)
