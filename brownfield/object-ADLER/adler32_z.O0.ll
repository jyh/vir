; ModuleID = 'adler32_z.c'
source_filename = "adler32_z.c"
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
  %14 = load ptr, ptr %buf.addr, align 8, !dbg !62
  %cmp12 = icmp eq ptr %14, null, !dbg !64
  br i1 %cmp12, label %if.then14, label %if.end15, !dbg !64

if.then14:                                        ; preds = %if.end11
  store i64 1, ptr %retval, align 8, !dbg !65
  br label %return, !dbg !65

if.end15:                                         ; preds = %if.end11
  %15 = load i64, ptr %len.addr, align 8, !dbg !66
  %cmp16 = icmp ult i64 %15, 16, !dbg !68
  br i1 %cmp16, label %if.then18, label %if.end29, !dbg !68

if.then18:                                        ; preds = %if.end15
  br label %while.cond, !dbg !69

while.cond:                                       ; preds = %while.body, %if.then18
  %16 = load i64, ptr %len.addr, align 8, !dbg !71
  %dec = add i64 %16, -1, !dbg !71
  store i64 %dec, ptr %len.addr, align 8, !dbg !71
  %tobool = icmp ne i64 %16, 0, !dbg !69
  br i1 %tobool, label %while.body, label %while.end, !dbg !69

while.body:                                       ; preds = %while.cond
  %17 = load ptr, ptr %buf.addr, align 8, !dbg !72
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %17, i32 1, !dbg !72
  store ptr %incdec.ptr, ptr %buf.addr, align 8, !dbg !72
  %18 = load i8, ptr %17, align 1, !dbg !74
  %conv19 = zext i8 %18 to i64, !dbg !74
  %19 = load i64, ptr %adler.addr, align 8, !dbg !75
  %add20 = add i64 %19, %conv19, !dbg !75
  store i64 %add20, ptr %adler.addr, align 8, !dbg !75
  %20 = load i64, ptr %adler.addr, align 8, !dbg !76
  %21 = load i64, ptr %sum2, align 8, !dbg !77
  %add21 = add i64 %21, %20, !dbg !77
  store i64 %add21, ptr %sum2, align 8, !dbg !77
  br label %while.cond, !dbg !69, !llvm.loop !78

while.end:                                        ; preds = %while.cond
  %22 = load i64, ptr %adler.addr, align 8, !dbg !81
  %cmp22 = icmp uge i64 %22, 65521, !dbg !83
  br i1 %cmp22, label %if.then24, label %if.end26, !dbg !83

if.then24:                                        ; preds = %while.end
  %23 = load i64, ptr %adler.addr, align 8, !dbg !84
  %sub25 = sub i64 %23, 65521, !dbg !84
  store i64 %sub25, ptr %adler.addr, align 8, !dbg !84
  br label %if.end26, !dbg !85

if.end26:                                         ; preds = %if.then24, %while.end
  %24 = load i64, ptr %sum2, align 8, !dbg !86
  %rem = urem i64 %24, 65521, !dbg !86
  store i64 %rem, ptr %sum2, align 8, !dbg !86
  %25 = load i64, ptr %adler.addr, align 8, !dbg !87
  %26 = load i64, ptr %sum2, align 8, !dbg !88
  %shl27 = shl i64 %26, 16, !dbg !89
  %or28 = or i64 %25, %shl27, !dbg !90
  store i64 %or28, ptr %retval, align 8, !dbg !91
  br label %return, !dbg !91

if.end29:                                         ; preds = %if.end15
  br label %while.cond30, !dbg !92

while.cond30:                                     ; preds = %do.end, %if.end29
  %27 = load i64, ptr %len.addr, align 8, !dbg !93
  %cmp31 = icmp uge i64 %27, 5552, !dbg !94
  br i1 %cmp31, label %while.body33, label %while.end103, !dbg !92

while.body33:                                     ; preds = %while.cond30
  %28 = load i64, ptr %len.addr, align 8, !dbg !95
  %sub34 = sub i64 %28, 5552, !dbg !95
  store i64 %sub34, ptr %len.addr, align 8, !dbg !95
  store i32 347, ptr %n, align 4, !dbg !97
  br label %do.body, !dbg !98

do.body:                                          ; preds = %do.cond, %while.body33
  %29 = load ptr, ptr %buf.addr, align 8, !dbg !99
  %arrayidx35 = getelementptr inbounds i8, ptr %29, i64 0, !dbg !99
  %30 = load i8, ptr %arrayidx35, align 1, !dbg !99
  %conv36 = zext i8 %30 to i64, !dbg !99
  %31 = load i64, ptr %adler.addr, align 8, !dbg !99
  %add37 = add i64 %31, %conv36, !dbg !99
  store i64 %add37, ptr %adler.addr, align 8, !dbg !99
  %32 = load i64, ptr %adler.addr, align 8, !dbg !99
  %33 = load i64, ptr %sum2, align 8, !dbg !99
  %add38 = add i64 %33, %32, !dbg !99
  store i64 %add38, ptr %sum2, align 8, !dbg !99
  %34 = load ptr, ptr %buf.addr, align 8, !dbg !102
  %arrayidx39 = getelementptr inbounds i8, ptr %34, i64 1, !dbg !102
  %35 = load i8, ptr %arrayidx39, align 1, !dbg !102
  %conv40 = zext i8 %35 to i64, !dbg !102
  %36 = load i64, ptr %adler.addr, align 8, !dbg !102
  %add41 = add i64 %36, %conv40, !dbg !102
  store i64 %add41, ptr %adler.addr, align 8, !dbg !102
  %37 = load i64, ptr %adler.addr, align 8, !dbg !102
  %38 = load i64, ptr %sum2, align 8, !dbg !102
  %add42 = add i64 %38, %37, !dbg !102
  store i64 %add42, ptr %sum2, align 8, !dbg !102
  %39 = load ptr, ptr %buf.addr, align 8, !dbg !104
  %arrayidx43 = getelementptr inbounds i8, ptr %39, i64 2, !dbg !104
  %40 = load i8, ptr %arrayidx43, align 1, !dbg !104
  %conv44 = zext i8 %40 to i64, !dbg !104
  %41 = load i64, ptr %adler.addr, align 8, !dbg !104
  %add45 = add i64 %41, %conv44, !dbg !104
  store i64 %add45, ptr %adler.addr, align 8, !dbg !104
  %42 = load i64, ptr %adler.addr, align 8, !dbg !104
  %43 = load i64, ptr %sum2, align 8, !dbg !104
  %add46 = add i64 %43, %42, !dbg !104
  store i64 %add46, ptr %sum2, align 8, !dbg !104
  %44 = load ptr, ptr %buf.addr, align 8, !dbg !106
  %arrayidx47 = getelementptr inbounds i8, ptr %44, i64 3, !dbg !106
  %45 = load i8, ptr %arrayidx47, align 1, !dbg !106
  %conv48 = zext i8 %45 to i64, !dbg !106
  %46 = load i64, ptr %adler.addr, align 8, !dbg !106
  %add49 = add i64 %46, %conv48, !dbg !106
  store i64 %add49, ptr %adler.addr, align 8, !dbg !106
  %47 = load i64, ptr %adler.addr, align 8, !dbg !106
  %48 = load i64, ptr %sum2, align 8, !dbg !106
  %add50 = add i64 %48, %47, !dbg !106
  store i64 %add50, ptr %sum2, align 8, !dbg !106
  %49 = load ptr, ptr %buf.addr, align 8, !dbg !108
  %arrayidx51 = getelementptr inbounds i8, ptr %49, i64 4, !dbg !108
  %50 = load i8, ptr %arrayidx51, align 1, !dbg !108
  %conv52 = zext i8 %50 to i64, !dbg !108
  %51 = load i64, ptr %adler.addr, align 8, !dbg !108
  %add53 = add i64 %51, %conv52, !dbg !108
  store i64 %add53, ptr %adler.addr, align 8, !dbg !108
  %52 = load i64, ptr %adler.addr, align 8, !dbg !108
  %53 = load i64, ptr %sum2, align 8, !dbg !108
  %add54 = add i64 %53, %52, !dbg !108
  store i64 %add54, ptr %sum2, align 8, !dbg !108
  %54 = load ptr, ptr %buf.addr, align 8, !dbg !110
  %arrayidx55 = getelementptr inbounds i8, ptr %54, i64 5, !dbg !110
  %55 = load i8, ptr %arrayidx55, align 1, !dbg !110
  %conv56 = zext i8 %55 to i64, !dbg !110
  %56 = load i64, ptr %adler.addr, align 8, !dbg !110
  %add57 = add i64 %56, %conv56, !dbg !110
  store i64 %add57, ptr %adler.addr, align 8, !dbg !110
  %57 = load i64, ptr %adler.addr, align 8, !dbg !110
  %58 = load i64, ptr %sum2, align 8, !dbg !110
  %add58 = add i64 %58, %57, !dbg !110
  store i64 %add58, ptr %sum2, align 8, !dbg !110
  %59 = load ptr, ptr %buf.addr, align 8, !dbg !112
  %arrayidx59 = getelementptr inbounds i8, ptr %59, i64 6, !dbg !112
  %60 = load i8, ptr %arrayidx59, align 1, !dbg !112
  %conv60 = zext i8 %60 to i64, !dbg !112
  %61 = load i64, ptr %adler.addr, align 8, !dbg !112
  %add61 = add i64 %61, %conv60, !dbg !112
  store i64 %add61, ptr %adler.addr, align 8, !dbg !112
  %62 = load i64, ptr %adler.addr, align 8, !dbg !112
  %63 = load i64, ptr %sum2, align 8, !dbg !112
  %add62 = add i64 %63, %62, !dbg !112
  store i64 %add62, ptr %sum2, align 8, !dbg !112
  %64 = load ptr, ptr %buf.addr, align 8, !dbg !114
  %arrayidx63 = getelementptr inbounds i8, ptr %64, i64 7, !dbg !114
  %65 = load i8, ptr %arrayidx63, align 1, !dbg !114
  %conv64 = zext i8 %65 to i64, !dbg !114
  %66 = load i64, ptr %adler.addr, align 8, !dbg !114
  %add65 = add i64 %66, %conv64, !dbg !114
  store i64 %add65, ptr %adler.addr, align 8, !dbg !114
  %67 = load i64, ptr %adler.addr, align 8, !dbg !114
  %68 = load i64, ptr %sum2, align 8, !dbg !114
  %add66 = add i64 %68, %67, !dbg !114
  store i64 %add66, ptr %sum2, align 8, !dbg !114
  %69 = load ptr, ptr %buf.addr, align 8, !dbg !116
  %arrayidx67 = getelementptr inbounds i8, ptr %69, i64 8, !dbg !116
  %70 = load i8, ptr %arrayidx67, align 1, !dbg !116
  %conv68 = zext i8 %70 to i64, !dbg !116
  %71 = load i64, ptr %adler.addr, align 8, !dbg !116
  %add69 = add i64 %71, %conv68, !dbg !116
  store i64 %add69, ptr %adler.addr, align 8, !dbg !116
  %72 = load i64, ptr %adler.addr, align 8, !dbg !116
  %73 = load i64, ptr %sum2, align 8, !dbg !116
  %add70 = add i64 %73, %72, !dbg !116
  store i64 %add70, ptr %sum2, align 8, !dbg !116
  %74 = load ptr, ptr %buf.addr, align 8, !dbg !118
  %arrayidx71 = getelementptr inbounds i8, ptr %74, i64 9, !dbg !118
  %75 = load i8, ptr %arrayidx71, align 1, !dbg !118
  %conv72 = zext i8 %75 to i64, !dbg !118
  %76 = load i64, ptr %adler.addr, align 8, !dbg !118
  %add73 = add i64 %76, %conv72, !dbg !118
  store i64 %add73, ptr %adler.addr, align 8, !dbg !118
  %77 = load i64, ptr %adler.addr, align 8, !dbg !118
  %78 = load i64, ptr %sum2, align 8, !dbg !118
  %add74 = add i64 %78, %77, !dbg !118
  store i64 %add74, ptr %sum2, align 8, !dbg !118
  %79 = load ptr, ptr %buf.addr, align 8, !dbg !120
  %arrayidx75 = getelementptr inbounds i8, ptr %79, i64 10, !dbg !120
  %80 = load i8, ptr %arrayidx75, align 1, !dbg !120
  %conv76 = zext i8 %80 to i64, !dbg !120
  %81 = load i64, ptr %adler.addr, align 8, !dbg !120
  %add77 = add i64 %81, %conv76, !dbg !120
  store i64 %add77, ptr %adler.addr, align 8, !dbg !120
  %82 = load i64, ptr %adler.addr, align 8, !dbg !120
  %83 = load i64, ptr %sum2, align 8, !dbg !120
  %add78 = add i64 %83, %82, !dbg !120
  store i64 %add78, ptr %sum2, align 8, !dbg !120
  %84 = load ptr, ptr %buf.addr, align 8, !dbg !122
  %arrayidx79 = getelementptr inbounds i8, ptr %84, i64 11, !dbg !122
  %85 = load i8, ptr %arrayidx79, align 1, !dbg !122
  %conv80 = zext i8 %85 to i64, !dbg !122
  %86 = load i64, ptr %adler.addr, align 8, !dbg !122
  %add81 = add i64 %86, %conv80, !dbg !122
  store i64 %add81, ptr %adler.addr, align 8, !dbg !122
  %87 = load i64, ptr %adler.addr, align 8, !dbg !122
  %88 = load i64, ptr %sum2, align 8, !dbg !122
  %add82 = add i64 %88, %87, !dbg !122
  store i64 %add82, ptr %sum2, align 8, !dbg !122
  %89 = load ptr, ptr %buf.addr, align 8, !dbg !124
  %arrayidx83 = getelementptr inbounds i8, ptr %89, i64 12, !dbg !124
  %90 = load i8, ptr %arrayidx83, align 1, !dbg !124
  %conv84 = zext i8 %90 to i64, !dbg !124
  %91 = load i64, ptr %adler.addr, align 8, !dbg !124
  %add85 = add i64 %91, %conv84, !dbg !124
  store i64 %add85, ptr %adler.addr, align 8, !dbg !124
  %92 = load i64, ptr %adler.addr, align 8, !dbg !124
  %93 = load i64, ptr %sum2, align 8, !dbg !124
  %add86 = add i64 %93, %92, !dbg !124
  store i64 %add86, ptr %sum2, align 8, !dbg !124
  %94 = load ptr, ptr %buf.addr, align 8, !dbg !126
  %arrayidx87 = getelementptr inbounds i8, ptr %94, i64 13, !dbg !126
  %95 = load i8, ptr %arrayidx87, align 1, !dbg !126
  %conv88 = zext i8 %95 to i64, !dbg !126
  %96 = load i64, ptr %adler.addr, align 8, !dbg !126
  %add89 = add i64 %96, %conv88, !dbg !126
  store i64 %add89, ptr %adler.addr, align 8, !dbg !126
  %97 = load i64, ptr %adler.addr, align 8, !dbg !126
  %98 = load i64, ptr %sum2, align 8, !dbg !126
  %add90 = add i64 %98, %97, !dbg !126
  store i64 %add90, ptr %sum2, align 8, !dbg !126
  %99 = load ptr, ptr %buf.addr, align 8, !dbg !128
  %arrayidx91 = getelementptr inbounds i8, ptr %99, i64 14, !dbg !128
  %100 = load i8, ptr %arrayidx91, align 1, !dbg !128
  %conv92 = zext i8 %100 to i64, !dbg !128
  %101 = load i64, ptr %adler.addr, align 8, !dbg !128
  %add93 = add i64 %101, %conv92, !dbg !128
  store i64 %add93, ptr %adler.addr, align 8, !dbg !128
  %102 = load i64, ptr %adler.addr, align 8, !dbg !128
  %103 = load i64, ptr %sum2, align 8, !dbg !128
  %add94 = add i64 %103, %102, !dbg !128
  store i64 %add94, ptr %sum2, align 8, !dbg !128
  %104 = load ptr, ptr %buf.addr, align 8, !dbg !130
  %arrayidx95 = getelementptr inbounds i8, ptr %104, i64 15, !dbg !130
  %105 = load i8, ptr %arrayidx95, align 1, !dbg !130
  %conv96 = zext i8 %105 to i64, !dbg !130
  %106 = load i64, ptr %adler.addr, align 8, !dbg !130
  %add97 = add i64 %106, %conv96, !dbg !130
  store i64 %add97, ptr %adler.addr, align 8, !dbg !130
  %107 = load i64, ptr %adler.addr, align 8, !dbg !130
  %108 = load i64, ptr %sum2, align 8, !dbg !130
  %add98 = add i64 %108, %107, !dbg !130
  store i64 %add98, ptr %sum2, align 8, !dbg !130
  %109 = load ptr, ptr %buf.addr, align 8, !dbg !132
  %add.ptr = getelementptr inbounds i8, ptr %109, i64 16, !dbg !132
  store ptr %add.ptr, ptr %buf.addr, align 8, !dbg !132
  br label %do.cond, !dbg !133

do.cond:                                          ; preds = %do.body
  %110 = load i32, ptr %n, align 4, !dbg !134
  %dec99 = add i32 %110, -1, !dbg !134
  store i32 %dec99, ptr %n, align 4, !dbg !134
  %tobool100 = icmp ne i32 %dec99, 0, !dbg !133
  br i1 %tobool100, label %do.body, label %do.end, !dbg !133, !llvm.loop !135

do.end:                                           ; preds = %do.cond
  %111 = load i64, ptr %adler.addr, align 8, !dbg !137
  %rem101 = urem i64 %111, 65521, !dbg !137
  store i64 %rem101, ptr %adler.addr, align 8, !dbg !137
  %112 = load i64, ptr %sum2, align 8, !dbg !138
  %rem102 = urem i64 %112, 65521, !dbg !138
  store i64 %rem102, ptr %sum2, align 8, !dbg !138
  br label %while.cond30, !dbg !92, !llvm.loop !139

while.end103:                                     ; preds = %while.cond30
  %113 = load i64, ptr %len.addr, align 8, !dbg !141
  %tobool104 = icmp ne i64 %113, 0, !dbg !141
  br i1 %tobool104, label %if.then105, label %if.end188, !dbg !141

if.then105:                                       ; preds = %while.end103
  br label %while.cond106, !dbg !143

while.cond106:                                    ; preds = %while.body109, %if.then105
  %114 = load i64, ptr %len.addr, align 8, !dbg !145
  %cmp107 = icmp uge i64 %114, 16, !dbg !146
  br i1 %cmp107, label %while.body109, label %while.end176, !dbg !143

while.body109:                                    ; preds = %while.cond106
  %115 = load i64, ptr %len.addr, align 8, !dbg !147
  %sub110 = sub i64 %115, 16, !dbg !147
  store i64 %sub110, ptr %len.addr, align 8, !dbg !147
  %116 = load ptr, ptr %buf.addr, align 8, !dbg !149
  %arrayidx111 = getelementptr inbounds i8, ptr %116, i64 0, !dbg !149
  %117 = load i8, ptr %arrayidx111, align 1, !dbg !149
  %conv112 = zext i8 %117 to i64, !dbg !149
  %118 = load i64, ptr %adler.addr, align 8, !dbg !149
  %add113 = add i64 %118, %conv112, !dbg !149
  store i64 %add113, ptr %adler.addr, align 8, !dbg !149
  %119 = load i64, ptr %adler.addr, align 8, !dbg !149
  %120 = load i64, ptr %sum2, align 8, !dbg !149
  %add114 = add i64 %120, %119, !dbg !149
  store i64 %add114, ptr %sum2, align 8, !dbg !149
  %121 = load ptr, ptr %buf.addr, align 8, !dbg !151
  %arrayidx115 = getelementptr inbounds i8, ptr %121, i64 1, !dbg !151
  %122 = load i8, ptr %arrayidx115, align 1, !dbg !151
  %conv116 = zext i8 %122 to i64, !dbg !151
  %123 = load i64, ptr %adler.addr, align 8, !dbg !151
  %add117 = add i64 %123, %conv116, !dbg !151
  store i64 %add117, ptr %adler.addr, align 8, !dbg !151
  %124 = load i64, ptr %adler.addr, align 8, !dbg !151
  %125 = load i64, ptr %sum2, align 8, !dbg !151
  %add118 = add i64 %125, %124, !dbg !151
  store i64 %add118, ptr %sum2, align 8, !dbg !151
  %126 = load ptr, ptr %buf.addr, align 8, !dbg !153
  %arrayidx119 = getelementptr inbounds i8, ptr %126, i64 2, !dbg !153
  %127 = load i8, ptr %arrayidx119, align 1, !dbg !153
  %conv120 = zext i8 %127 to i64, !dbg !153
  %128 = load i64, ptr %adler.addr, align 8, !dbg !153
  %add121 = add i64 %128, %conv120, !dbg !153
  store i64 %add121, ptr %adler.addr, align 8, !dbg !153
  %129 = load i64, ptr %adler.addr, align 8, !dbg !153
  %130 = load i64, ptr %sum2, align 8, !dbg !153
  %add122 = add i64 %130, %129, !dbg !153
  store i64 %add122, ptr %sum2, align 8, !dbg !153
  %131 = load ptr, ptr %buf.addr, align 8, !dbg !155
  %arrayidx123 = getelementptr inbounds i8, ptr %131, i64 3, !dbg !155
  %132 = load i8, ptr %arrayidx123, align 1, !dbg !155
  %conv124 = zext i8 %132 to i64, !dbg !155
  %133 = load i64, ptr %adler.addr, align 8, !dbg !155
  %add125 = add i64 %133, %conv124, !dbg !155
  store i64 %add125, ptr %adler.addr, align 8, !dbg !155
  %134 = load i64, ptr %adler.addr, align 8, !dbg !155
  %135 = load i64, ptr %sum2, align 8, !dbg !155
  %add126 = add i64 %135, %134, !dbg !155
  store i64 %add126, ptr %sum2, align 8, !dbg !155
  %136 = load ptr, ptr %buf.addr, align 8, !dbg !157
  %arrayidx127 = getelementptr inbounds i8, ptr %136, i64 4, !dbg !157
  %137 = load i8, ptr %arrayidx127, align 1, !dbg !157
  %conv128 = zext i8 %137 to i64, !dbg !157
  %138 = load i64, ptr %adler.addr, align 8, !dbg !157
  %add129 = add i64 %138, %conv128, !dbg !157
  store i64 %add129, ptr %adler.addr, align 8, !dbg !157
  %139 = load i64, ptr %adler.addr, align 8, !dbg !157
  %140 = load i64, ptr %sum2, align 8, !dbg !157
  %add130 = add i64 %140, %139, !dbg !157
  store i64 %add130, ptr %sum2, align 8, !dbg !157
  %141 = load ptr, ptr %buf.addr, align 8, !dbg !159
  %arrayidx131 = getelementptr inbounds i8, ptr %141, i64 5, !dbg !159
  %142 = load i8, ptr %arrayidx131, align 1, !dbg !159
  %conv132 = zext i8 %142 to i64, !dbg !159
  %143 = load i64, ptr %adler.addr, align 8, !dbg !159
  %add133 = add i64 %143, %conv132, !dbg !159
  store i64 %add133, ptr %adler.addr, align 8, !dbg !159
  %144 = load i64, ptr %adler.addr, align 8, !dbg !159
  %145 = load i64, ptr %sum2, align 8, !dbg !159
  %add134 = add i64 %145, %144, !dbg !159
  store i64 %add134, ptr %sum2, align 8, !dbg !159
  %146 = load ptr, ptr %buf.addr, align 8, !dbg !161
  %arrayidx135 = getelementptr inbounds i8, ptr %146, i64 6, !dbg !161
  %147 = load i8, ptr %arrayidx135, align 1, !dbg !161
  %conv136 = zext i8 %147 to i64, !dbg !161
  %148 = load i64, ptr %adler.addr, align 8, !dbg !161
  %add137 = add i64 %148, %conv136, !dbg !161
  store i64 %add137, ptr %adler.addr, align 8, !dbg !161
  %149 = load i64, ptr %adler.addr, align 8, !dbg !161
  %150 = load i64, ptr %sum2, align 8, !dbg !161
  %add138 = add i64 %150, %149, !dbg !161
  store i64 %add138, ptr %sum2, align 8, !dbg !161
  %151 = load ptr, ptr %buf.addr, align 8, !dbg !163
  %arrayidx139 = getelementptr inbounds i8, ptr %151, i64 7, !dbg !163
  %152 = load i8, ptr %arrayidx139, align 1, !dbg !163
  %conv140 = zext i8 %152 to i64, !dbg !163
  %153 = load i64, ptr %adler.addr, align 8, !dbg !163
  %add141 = add i64 %153, %conv140, !dbg !163
  store i64 %add141, ptr %adler.addr, align 8, !dbg !163
  %154 = load i64, ptr %adler.addr, align 8, !dbg !163
  %155 = load i64, ptr %sum2, align 8, !dbg !163
  %add142 = add i64 %155, %154, !dbg !163
  store i64 %add142, ptr %sum2, align 8, !dbg !163
  %156 = load ptr, ptr %buf.addr, align 8, !dbg !165
  %arrayidx143 = getelementptr inbounds i8, ptr %156, i64 8, !dbg !165
  %157 = load i8, ptr %arrayidx143, align 1, !dbg !165
  %conv144 = zext i8 %157 to i64, !dbg !165
  %158 = load i64, ptr %adler.addr, align 8, !dbg !165
  %add145 = add i64 %158, %conv144, !dbg !165
  store i64 %add145, ptr %adler.addr, align 8, !dbg !165
  %159 = load i64, ptr %adler.addr, align 8, !dbg !165
  %160 = load i64, ptr %sum2, align 8, !dbg !165
  %add146 = add i64 %160, %159, !dbg !165
  store i64 %add146, ptr %sum2, align 8, !dbg !165
  %161 = load ptr, ptr %buf.addr, align 8, !dbg !167
  %arrayidx147 = getelementptr inbounds i8, ptr %161, i64 9, !dbg !167
  %162 = load i8, ptr %arrayidx147, align 1, !dbg !167
  %conv148 = zext i8 %162 to i64, !dbg !167
  %163 = load i64, ptr %adler.addr, align 8, !dbg !167
  %add149 = add i64 %163, %conv148, !dbg !167
  store i64 %add149, ptr %adler.addr, align 8, !dbg !167
  %164 = load i64, ptr %adler.addr, align 8, !dbg !167
  %165 = load i64, ptr %sum2, align 8, !dbg !167
  %add150 = add i64 %165, %164, !dbg !167
  store i64 %add150, ptr %sum2, align 8, !dbg !167
  %166 = load ptr, ptr %buf.addr, align 8, !dbg !169
  %arrayidx151 = getelementptr inbounds i8, ptr %166, i64 10, !dbg !169
  %167 = load i8, ptr %arrayidx151, align 1, !dbg !169
  %conv152 = zext i8 %167 to i64, !dbg !169
  %168 = load i64, ptr %adler.addr, align 8, !dbg !169
  %add153 = add i64 %168, %conv152, !dbg !169
  store i64 %add153, ptr %adler.addr, align 8, !dbg !169
  %169 = load i64, ptr %adler.addr, align 8, !dbg !169
  %170 = load i64, ptr %sum2, align 8, !dbg !169
  %add154 = add i64 %170, %169, !dbg !169
  store i64 %add154, ptr %sum2, align 8, !dbg !169
  %171 = load ptr, ptr %buf.addr, align 8, !dbg !171
  %arrayidx155 = getelementptr inbounds i8, ptr %171, i64 11, !dbg !171
  %172 = load i8, ptr %arrayidx155, align 1, !dbg !171
  %conv156 = zext i8 %172 to i64, !dbg !171
  %173 = load i64, ptr %adler.addr, align 8, !dbg !171
  %add157 = add i64 %173, %conv156, !dbg !171
  store i64 %add157, ptr %adler.addr, align 8, !dbg !171
  %174 = load i64, ptr %adler.addr, align 8, !dbg !171
  %175 = load i64, ptr %sum2, align 8, !dbg !171
  %add158 = add i64 %175, %174, !dbg !171
  store i64 %add158, ptr %sum2, align 8, !dbg !171
  %176 = load ptr, ptr %buf.addr, align 8, !dbg !173
  %arrayidx159 = getelementptr inbounds i8, ptr %176, i64 12, !dbg !173
  %177 = load i8, ptr %arrayidx159, align 1, !dbg !173
  %conv160 = zext i8 %177 to i64, !dbg !173
  %178 = load i64, ptr %adler.addr, align 8, !dbg !173
  %add161 = add i64 %178, %conv160, !dbg !173
  store i64 %add161, ptr %adler.addr, align 8, !dbg !173
  %179 = load i64, ptr %adler.addr, align 8, !dbg !173
  %180 = load i64, ptr %sum2, align 8, !dbg !173
  %add162 = add i64 %180, %179, !dbg !173
  store i64 %add162, ptr %sum2, align 8, !dbg !173
  %181 = load ptr, ptr %buf.addr, align 8, !dbg !175
  %arrayidx163 = getelementptr inbounds i8, ptr %181, i64 13, !dbg !175
  %182 = load i8, ptr %arrayidx163, align 1, !dbg !175
  %conv164 = zext i8 %182 to i64, !dbg !175
  %183 = load i64, ptr %adler.addr, align 8, !dbg !175
  %add165 = add i64 %183, %conv164, !dbg !175
  store i64 %add165, ptr %adler.addr, align 8, !dbg !175
  %184 = load i64, ptr %adler.addr, align 8, !dbg !175
  %185 = load i64, ptr %sum2, align 8, !dbg !175
  %add166 = add i64 %185, %184, !dbg !175
  store i64 %add166, ptr %sum2, align 8, !dbg !175
  %186 = load ptr, ptr %buf.addr, align 8, !dbg !177
  %arrayidx167 = getelementptr inbounds i8, ptr %186, i64 14, !dbg !177
  %187 = load i8, ptr %arrayidx167, align 1, !dbg !177
  %conv168 = zext i8 %187 to i64, !dbg !177
  %188 = load i64, ptr %adler.addr, align 8, !dbg !177
  %add169 = add i64 %188, %conv168, !dbg !177
  store i64 %add169, ptr %adler.addr, align 8, !dbg !177
  %189 = load i64, ptr %adler.addr, align 8, !dbg !177
  %190 = load i64, ptr %sum2, align 8, !dbg !177
  %add170 = add i64 %190, %189, !dbg !177
  store i64 %add170, ptr %sum2, align 8, !dbg !177
  %191 = load ptr, ptr %buf.addr, align 8, !dbg !179
  %arrayidx171 = getelementptr inbounds i8, ptr %191, i64 15, !dbg !179
  %192 = load i8, ptr %arrayidx171, align 1, !dbg !179
  %conv172 = zext i8 %192 to i64, !dbg !179
  %193 = load i64, ptr %adler.addr, align 8, !dbg !179
  %add173 = add i64 %193, %conv172, !dbg !179
  store i64 %add173, ptr %adler.addr, align 8, !dbg !179
  %194 = load i64, ptr %adler.addr, align 8, !dbg !179
  %195 = load i64, ptr %sum2, align 8, !dbg !179
  %add174 = add i64 %195, %194, !dbg !179
  store i64 %add174, ptr %sum2, align 8, !dbg !179
  %196 = load ptr, ptr %buf.addr, align 8, !dbg !181
  %add.ptr175 = getelementptr inbounds i8, ptr %196, i64 16, !dbg !181
  store ptr %add.ptr175, ptr %buf.addr, align 8, !dbg !181
  br label %while.cond106, !dbg !143, !llvm.loop !182

while.end176:                                     ; preds = %while.cond106
  br label %while.cond177, !dbg !184

while.cond177:                                    ; preds = %while.body180, %while.end176
  %197 = load i64, ptr %len.addr, align 8, !dbg !185
  %dec178 = add i64 %197, -1, !dbg !185
  store i64 %dec178, ptr %len.addr, align 8, !dbg !185
  %tobool179 = icmp ne i64 %197, 0, !dbg !184
  br i1 %tobool179, label %while.body180, label %while.end185, !dbg !184

while.body180:                                    ; preds = %while.cond177
  %198 = load ptr, ptr %buf.addr, align 8, !dbg !186
  %incdec.ptr181 = getelementptr inbounds nuw i8, ptr %198, i32 1, !dbg !186
  store ptr %incdec.ptr181, ptr %buf.addr, align 8, !dbg !186
  %199 = load i8, ptr %198, align 1, !dbg !188
  %conv182 = zext i8 %199 to i64, !dbg !188
  %200 = load i64, ptr %adler.addr, align 8, !dbg !189
  %add183 = add i64 %200, %conv182, !dbg !189
  store i64 %add183, ptr %adler.addr, align 8, !dbg !189
  %201 = load i64, ptr %adler.addr, align 8, !dbg !190
  %202 = load i64, ptr %sum2, align 8, !dbg !191
  %add184 = add i64 %202, %201, !dbg !191
  store i64 %add184, ptr %sum2, align 8, !dbg !191
  br label %while.cond177, !dbg !184, !llvm.loop !192

while.end185:                                     ; preds = %while.cond177
  %203 = load i64, ptr %adler.addr, align 8, !dbg !194
  %rem186 = urem i64 %203, 65521, !dbg !194
  store i64 %rem186, ptr %adler.addr, align 8, !dbg !194
  %204 = load i64, ptr %sum2, align 8, !dbg !195
  %rem187 = urem i64 %204, 65521, !dbg !195
  store i64 %rem187, ptr %sum2, align 8, !dbg !195
  br label %if.end188, !dbg !196

if.end188:                                        ; preds = %while.end185, %while.end103
  %205 = load i64, ptr %adler.addr, align 8, !dbg !197
  %206 = load i64, ptr %sum2, align 8, !dbg !198
  %shl189 = shl i64 %206, 16, !dbg !199
  %or190 = or i64 %205, %shl189, !dbg !200
  store i64 %or190, ptr %retval, align 8, !dbg !201
  br label %return, !dbg !201

return:                                           ; preds = %if.end188, %if.end26, %if.then14, %if.end10
  %207 = load i64, ptr %retval, align 8, !dbg !202
  ret i64 %207, !dbg !202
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
!8 = !DIFile(filename: "adler32_z.c", directory: ".", checksumkind: CSK_MD5, checksum: "98d4de9be70b2455b0f92e735c5f0fa4")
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
!62 = !DILocation(line: 45, column: 9, scope: !63)
!63 = distinct !DILexicalBlock(scope: !10, file: !8, line: 45, column: 9)
!64 = !DILocation(line: 45, column: 13, scope: !63)
!65 = !DILocation(line: 46, column: 9, scope: !63)
!66 = !DILocation(line: 49, column: 9, scope: !67)
!67 = distinct !DILexicalBlock(scope: !10, file: !8, line: 49, column: 9)
!68 = !DILocation(line: 49, column: 13, scope: !67)
!69 = !DILocation(line: 50, column: 9, scope: !70)
!70 = distinct !DILexicalBlock(scope: !67, file: !8, line: 49, column: 19)
!71 = !DILocation(line: 50, column: 19, scope: !70)
!72 = !DILocation(line: 51, column: 26, scope: !73)
!73 = distinct !DILexicalBlock(scope: !70, file: !8, line: 50, column: 23)
!74 = !DILocation(line: 51, column: 22, scope: !73)
!75 = !DILocation(line: 51, column: 19, scope: !73)
!76 = !DILocation(line: 52, column: 21, scope: !73)
!77 = !DILocation(line: 52, column: 18, scope: !73)
!78 = distinct !{!78, !69, !79, !80}
!79 = !DILocation(line: 53, column: 9, scope: !70)
!80 = !{!"llvm.loop.mustprogress"}
!81 = !DILocation(line: 54, column: 13, scope: !82)
!82 = distinct !DILexicalBlock(scope: !70, file: !8, line: 54, column: 13)
!83 = !DILocation(line: 54, column: 19, scope: !82)
!84 = !DILocation(line: 55, column: 19, scope: !82)
!85 = !DILocation(line: 55, column: 13, scope: !82)
!86 = !DILocation(line: 56, column: 9, scope: !70)
!87 = !DILocation(line: 57, column: 16, scope: !70)
!88 = !DILocation(line: 57, column: 25, scope: !70)
!89 = !DILocation(line: 57, column: 30, scope: !70)
!90 = !DILocation(line: 57, column: 22, scope: !70)
!91 = !DILocation(line: 57, column: 9, scope: !70)
!92 = !DILocation(line: 61, column: 5, scope: !10)
!93 = !DILocation(line: 61, column: 12, scope: !10)
!94 = !DILocation(line: 61, column: 16, scope: !10)
!95 = !DILocation(line: 62, column: 13, scope: !96)
!96 = distinct !DILexicalBlock(scope: !10, file: !8, line: 61, column: 25)
!97 = !DILocation(line: 63, column: 11, scope: !96)
!98 = !DILocation(line: 64, column: 9, scope: !96)
!99 = !DILocation(line: 65, column: 13, scope: !100)
!100 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!101 = distinct !DILexicalBlock(scope: !96, file: !8, line: 64, column: 12)
!102 = !DILocation(line: 65, column: 13, scope: !103)
!103 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!104 = !DILocation(line: 65, column: 13, scope: !105)
!105 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!106 = !DILocation(line: 65, column: 13, scope: !107)
!107 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!108 = !DILocation(line: 65, column: 13, scope: !109)
!109 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!110 = !DILocation(line: 65, column: 13, scope: !111)
!111 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!112 = !DILocation(line: 65, column: 13, scope: !113)
!113 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!114 = !DILocation(line: 65, column: 13, scope: !115)
!115 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!116 = !DILocation(line: 65, column: 13, scope: !117)
!117 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!118 = !DILocation(line: 65, column: 13, scope: !119)
!119 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!120 = !DILocation(line: 65, column: 13, scope: !121)
!121 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!122 = !DILocation(line: 65, column: 13, scope: !123)
!123 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!124 = !DILocation(line: 65, column: 13, scope: !125)
!125 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!126 = !DILocation(line: 65, column: 13, scope: !127)
!127 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!128 = !DILocation(line: 65, column: 13, scope: !129)
!129 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!130 = !DILocation(line: 65, column: 13, scope: !131)
!131 = distinct !DILexicalBlock(scope: !101, file: !8, line: 65, column: 13)
!132 = !DILocation(line: 66, column: 17, scope: !101)
!133 = !DILocation(line: 67, column: 9, scope: !101)
!134 = !DILocation(line: 67, column: 18, scope: !96)
!135 = distinct !{!135, !98, !136, !80}
!136 = !DILocation(line: 67, column: 21, scope: !96)
!137 = !DILocation(line: 68, column: 9, scope: !96)
!138 = !DILocation(line: 69, column: 9, scope: !96)
!139 = distinct !{!139, !92, !140, !80}
!140 = !DILocation(line: 70, column: 5, scope: !10)
!141 = !DILocation(line: 73, column: 9, scope: !142)
!142 = distinct !DILexicalBlock(scope: !10, file: !8, line: 73, column: 9)
!143 = !DILocation(line: 74, column: 9, scope: !144)
!144 = distinct !DILexicalBlock(scope: !142, file: !8, line: 73, column: 14)
!145 = !DILocation(line: 74, column: 16, scope: !144)
!146 = !DILocation(line: 74, column: 20, scope: !144)
!147 = !DILocation(line: 75, column: 17, scope: !148)
!148 = distinct !DILexicalBlock(scope: !144, file: !8, line: 74, column: 27)
!149 = !DILocation(line: 76, column: 13, scope: !150)
!150 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!151 = !DILocation(line: 76, column: 13, scope: !152)
!152 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!153 = !DILocation(line: 76, column: 13, scope: !154)
!154 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!155 = !DILocation(line: 76, column: 13, scope: !156)
!156 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!157 = !DILocation(line: 76, column: 13, scope: !158)
!158 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!159 = !DILocation(line: 76, column: 13, scope: !160)
!160 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!161 = !DILocation(line: 76, column: 13, scope: !162)
!162 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!163 = !DILocation(line: 76, column: 13, scope: !164)
!164 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!165 = !DILocation(line: 76, column: 13, scope: !166)
!166 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!167 = !DILocation(line: 76, column: 13, scope: !168)
!168 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!169 = !DILocation(line: 76, column: 13, scope: !170)
!170 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!171 = !DILocation(line: 76, column: 13, scope: !172)
!172 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!173 = !DILocation(line: 76, column: 13, scope: !174)
!174 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!175 = !DILocation(line: 76, column: 13, scope: !176)
!176 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!177 = !DILocation(line: 76, column: 13, scope: !178)
!178 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!179 = !DILocation(line: 76, column: 13, scope: !180)
!180 = distinct !DILexicalBlock(scope: !148, file: !8, line: 76, column: 13)
!181 = !DILocation(line: 77, column: 17, scope: !148)
!182 = distinct !{!182, !143, !183, !80}
!183 = !DILocation(line: 78, column: 9, scope: !144)
!184 = !DILocation(line: 79, column: 9, scope: !144)
!185 = !DILocation(line: 79, column: 19, scope: !144)
!186 = !DILocation(line: 80, column: 26, scope: !187)
!187 = distinct !DILexicalBlock(scope: !144, file: !8, line: 79, column: 23)
!188 = !DILocation(line: 80, column: 22, scope: !187)
!189 = !DILocation(line: 80, column: 19, scope: !187)
!190 = !DILocation(line: 81, column: 21, scope: !187)
!191 = !DILocation(line: 81, column: 18, scope: !187)
!192 = distinct !{!192, !184, !193, !80}
!193 = !DILocation(line: 82, column: 9, scope: !144)
!194 = !DILocation(line: 83, column: 9, scope: !144)
!195 = !DILocation(line: 84, column: 9, scope: !144)
!196 = !DILocation(line: 85, column: 5, scope: !144)
!197 = !DILocation(line: 88, column: 12, scope: !10)
!198 = !DILocation(line: 88, column: 21, scope: !10)
!199 = !DILocation(line: 88, column: 26, scope: !10)
!200 = !DILocation(line: 88, column: 18, scope: !10)
!201 = !DILocation(line: 88, column: 5, scope: !10)
!202 = !DILocation(line: 89, column: 1, scope: !10)
