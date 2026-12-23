; ModuleID = 'adler32_z_V2.c'
source_filename = "adler32_z_V2.c"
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
  %o = alloca i64, align 8
  store i64 %adler, ptr %adler.addr, align 8
    #dbg_declare(ptr %adler.addr, !23, !DIExpression(), !24)
  store ptr %buf, ptr %buf.addr, align 8
    #dbg_declare(ptr %buf.addr, !25, !DIExpression(), !26)
  store i64 %len, ptr %len.addr, align 8
    #dbg_declare(ptr %len.addr, !27, !DIExpression(), !28)
    #dbg_declare(ptr %sum2, !29, !DIExpression(), !30)
    #dbg_declare(ptr %n, !31, !DIExpression(), !33)
    #dbg_declare(ptr %o, !34, !DIExpression(), !35)
  store i64 0, ptr %o, align 8, !dbg !35
  %0 = load i64, ptr %adler.addr, align 8, !dbg !36
  %shr = lshr i64 %0, 16, !dbg !37
  %and = and i64 %shr, 65535, !dbg !38
  store i64 %and, ptr %sum2, align 8, !dbg !39
  %1 = load i64, ptr %adler.addr, align 8, !dbg !40
  %and1 = and i64 %1, 65535, !dbg !40
  store i64 %and1, ptr %adler.addr, align 8, !dbg !40
  %2 = load i64, ptr %len.addr, align 8, !dbg !41
  %cmp = icmp eq i64 %2, 1, !dbg !43
  br i1 %cmp, label %if.then, label %if.end11, !dbg !43

if.then:                                          ; preds = %entry
  %3 = load ptr, ptr %buf.addr, align 8, !dbg !44
  %arrayidx = getelementptr inbounds i8, ptr %3, i64 0, !dbg !44
  %4 = load i8, ptr %arrayidx, align 1, !dbg !44
  %conv = zext i8 %4 to i64, !dbg !44
  %5 = load i64, ptr %adler.addr, align 8, !dbg !46
  %add = add i64 %5, %conv, !dbg !46
  store i64 %add, ptr %adler.addr, align 8, !dbg !46
  %6 = load i64, ptr %adler.addr, align 8, !dbg !47
  %cmp2 = icmp uge i64 %6, 65521, !dbg !49
  br i1 %cmp2, label %if.then4, label %if.end, !dbg !49

if.then4:                                         ; preds = %if.then
  %7 = load i64, ptr %adler.addr, align 8, !dbg !50
  %sub = sub i64 %7, 65521, !dbg !50
  store i64 %sub, ptr %adler.addr, align 8, !dbg !50
  br label %if.end, !dbg !51

if.end:                                           ; preds = %if.then4, %if.then
  %8 = load i64, ptr %adler.addr, align 8, !dbg !52
  %9 = load i64, ptr %sum2, align 8, !dbg !53
  %add5 = add i64 %9, %8, !dbg !53
  store i64 %add5, ptr %sum2, align 8, !dbg !53
  %10 = load i64, ptr %sum2, align 8, !dbg !54
  %cmp6 = icmp uge i64 %10, 65521, !dbg !56
  br i1 %cmp6, label %if.then8, label %if.end10, !dbg !56

if.then8:                                         ; preds = %if.end
  %11 = load i64, ptr %sum2, align 8, !dbg !57
  %sub9 = sub i64 %11, 65521, !dbg !57
  store i64 %sub9, ptr %sum2, align 8, !dbg !57
  br label %if.end10, !dbg !58

if.end10:                                         ; preds = %if.then8, %if.end
  %12 = load i64, ptr %adler.addr, align 8, !dbg !59
  %13 = load i64, ptr %sum2, align 8, !dbg !60
  %shl = shl i64 %13, 16, !dbg !61
  %or = or i64 %12, %shl, !dbg !62
  store i64 %or, ptr %retval, align 8, !dbg !63
  br label %return, !dbg !63

if.end11:                                         ; preds = %entry
  %14 = load i64, ptr %len.addr, align 8, !dbg !64
  %cmp12 = icmp ult i64 %14, 16, !dbg !66
  br i1 %cmp12, label %if.then14, label %if.end26, !dbg !66

if.then14:                                        ; preds = %if.end11
  br label %while.cond, !dbg !67

while.cond:                                       ; preds = %while.body, %if.then14
  %15 = load i64, ptr %len.addr, align 8, !dbg !69
  %dec = add i64 %15, -1, !dbg !69
  store i64 %dec, ptr %len.addr, align 8, !dbg !69
  %tobool = icmp ne i64 %15, 0, !dbg !67
  br i1 %tobool, label %while.body, label %while.end, !dbg !67

while.body:                                       ; preds = %while.cond
  %16 = load ptr, ptr %buf.addr, align 8, !dbg !70
  %17 = load i64, ptr %o, align 8, !dbg !72
  %inc = add i64 %17, 1, !dbg !72
  store i64 %inc, ptr %o, align 8, !dbg !72
  %arrayidx15 = getelementptr inbounds nuw i8, ptr %16, i64 %17, !dbg !70
  %18 = load i8, ptr %arrayidx15, align 1, !dbg !70
  %conv16 = zext i8 %18 to i64, !dbg !70
  %19 = load i64, ptr %adler.addr, align 8, !dbg !73
  %add17 = add i64 %19, %conv16, !dbg !73
  store i64 %add17, ptr %adler.addr, align 8, !dbg !73
  %20 = load i64, ptr %adler.addr, align 8, !dbg !74
  %21 = load i64, ptr %sum2, align 8, !dbg !75
  %add18 = add i64 %21, %20, !dbg !75
  store i64 %add18, ptr %sum2, align 8, !dbg !75
  br label %while.cond, !dbg !67, !llvm.loop !76

while.end:                                        ; preds = %while.cond
  %22 = load i64, ptr %adler.addr, align 8, !dbg !79
  %cmp19 = icmp uge i64 %22, 65521, !dbg !81
  br i1 %cmp19, label %if.then21, label %if.end23, !dbg !81

if.then21:                                        ; preds = %while.end
  %23 = load i64, ptr %adler.addr, align 8, !dbg !82
  %sub22 = sub i64 %23, 65521, !dbg !82
  store i64 %sub22, ptr %adler.addr, align 8, !dbg !82
  br label %if.end23, !dbg !83

if.end23:                                         ; preds = %if.then21, %while.end
  %24 = load i64, ptr %sum2, align 8, !dbg !84
  %rem = urem i64 %24, 65521, !dbg !84
  store i64 %rem, ptr %sum2, align 8, !dbg !84
  %25 = load i64, ptr %adler.addr, align 8, !dbg !85
  %26 = load i64, ptr %sum2, align 8, !dbg !86
  %shl24 = shl i64 %26, 16, !dbg !87
  %or25 = or i64 %25, %shl24, !dbg !88
  store i64 %or25, ptr %retval, align 8, !dbg !89
  br label %return, !dbg !89

if.end26:                                         ; preds = %if.end11
  br label %while.cond27, !dbg !90

while.cond27:                                     ; preds = %do.end, %if.end26
  %27 = load i64, ptr %len.addr, align 8, !dbg !91
  %cmp28 = icmp uge i64 %27, 5552, !dbg !92
  br i1 %cmp28, label %while.body30, label %while.end133, !dbg !90

while.body30:                                     ; preds = %while.cond27
  %28 = load i64, ptr %len.addr, align 8, !dbg !93
  %sub31 = sub i64 %28, 5552, !dbg !93
  store i64 %sub31, ptr %len.addr, align 8, !dbg !93
  store i32 347, ptr %n, align 4, !dbg !95
  br label %do.body, !dbg !96

do.body:                                          ; preds = %do.cond, %while.body30
  %29 = load ptr, ptr %buf.addr, align 8, !dbg !97
  %30 = load i64, ptr %o, align 8, !dbg !97
  %arrayidx32 = getelementptr inbounds nuw i8, ptr %29, i64 %30, !dbg !97
  %31 = load i8, ptr %arrayidx32, align 1, !dbg !97
  %conv33 = zext i8 %31 to i64, !dbg !97
  %32 = load i64, ptr %adler.addr, align 8, !dbg !97
  %add34 = add i64 %32, %conv33, !dbg !97
  store i64 %add34, ptr %adler.addr, align 8, !dbg !97
  %33 = load i64, ptr %adler.addr, align 8, !dbg !97
  %34 = load i64, ptr %sum2, align 8, !dbg !97
  %add35 = add i64 %34, %33, !dbg !97
  store i64 %add35, ptr %sum2, align 8, !dbg !97
  %35 = load ptr, ptr %buf.addr, align 8, !dbg !100
  %36 = load i64, ptr %o, align 8, !dbg !100
  %add36 = add i64 %36, 1, !dbg !100
  %arrayidx37 = getelementptr inbounds nuw i8, ptr %35, i64 %add36, !dbg !100
  %37 = load i8, ptr %arrayidx37, align 1, !dbg !100
  %conv38 = zext i8 %37 to i64, !dbg !100
  %38 = load i64, ptr %adler.addr, align 8, !dbg !100
  %add39 = add i64 %38, %conv38, !dbg !100
  store i64 %add39, ptr %adler.addr, align 8, !dbg !100
  %39 = load i64, ptr %adler.addr, align 8, !dbg !100
  %40 = load i64, ptr %sum2, align 8, !dbg !100
  %add40 = add i64 %40, %39, !dbg !100
  store i64 %add40, ptr %sum2, align 8, !dbg !100
  %41 = load ptr, ptr %buf.addr, align 8, !dbg !102
  %42 = load i64, ptr %o, align 8, !dbg !102
  %add41 = add i64 %42, 2, !dbg !102
  %arrayidx42 = getelementptr inbounds nuw i8, ptr %41, i64 %add41, !dbg !102
  %43 = load i8, ptr %arrayidx42, align 1, !dbg !102
  %conv43 = zext i8 %43 to i64, !dbg !102
  %44 = load i64, ptr %adler.addr, align 8, !dbg !102
  %add44 = add i64 %44, %conv43, !dbg !102
  store i64 %add44, ptr %adler.addr, align 8, !dbg !102
  %45 = load i64, ptr %adler.addr, align 8, !dbg !102
  %46 = load i64, ptr %sum2, align 8, !dbg !102
  %add45 = add i64 %46, %45, !dbg !102
  store i64 %add45, ptr %sum2, align 8, !dbg !102
  %47 = load ptr, ptr %buf.addr, align 8, !dbg !104
  %48 = load i64, ptr %o, align 8, !dbg !104
  %add46 = add i64 %48, 2, !dbg !104
  %add47 = add i64 %add46, 1, !dbg !104
  %arrayidx48 = getelementptr inbounds nuw i8, ptr %47, i64 %add47, !dbg !104
  %49 = load i8, ptr %arrayidx48, align 1, !dbg !104
  %conv49 = zext i8 %49 to i64, !dbg !104
  %50 = load i64, ptr %adler.addr, align 8, !dbg !104
  %add50 = add i64 %50, %conv49, !dbg !104
  store i64 %add50, ptr %adler.addr, align 8, !dbg !104
  %51 = load i64, ptr %adler.addr, align 8, !dbg !104
  %52 = load i64, ptr %sum2, align 8, !dbg !104
  %add51 = add i64 %52, %51, !dbg !104
  store i64 %add51, ptr %sum2, align 8, !dbg !104
  %53 = load ptr, ptr %buf.addr, align 8, !dbg !106
  %54 = load i64, ptr %o, align 8, !dbg !106
  %add52 = add i64 %54, 4, !dbg !106
  %arrayidx53 = getelementptr inbounds nuw i8, ptr %53, i64 %add52, !dbg !106
  %55 = load i8, ptr %arrayidx53, align 1, !dbg !106
  %conv54 = zext i8 %55 to i64, !dbg !106
  %56 = load i64, ptr %adler.addr, align 8, !dbg !106
  %add55 = add i64 %56, %conv54, !dbg !106
  store i64 %add55, ptr %adler.addr, align 8, !dbg !106
  %57 = load i64, ptr %adler.addr, align 8, !dbg !106
  %58 = load i64, ptr %sum2, align 8, !dbg !106
  %add56 = add i64 %58, %57, !dbg !106
  store i64 %add56, ptr %sum2, align 8, !dbg !106
  %59 = load ptr, ptr %buf.addr, align 8, !dbg !108
  %60 = load i64, ptr %o, align 8, !dbg !108
  %add57 = add i64 %60, 4, !dbg !108
  %add58 = add i64 %add57, 1, !dbg !108
  %arrayidx59 = getelementptr inbounds nuw i8, ptr %59, i64 %add58, !dbg !108
  %61 = load i8, ptr %arrayidx59, align 1, !dbg !108
  %conv60 = zext i8 %61 to i64, !dbg !108
  %62 = load i64, ptr %adler.addr, align 8, !dbg !108
  %add61 = add i64 %62, %conv60, !dbg !108
  store i64 %add61, ptr %adler.addr, align 8, !dbg !108
  %63 = load i64, ptr %adler.addr, align 8, !dbg !108
  %64 = load i64, ptr %sum2, align 8, !dbg !108
  %add62 = add i64 %64, %63, !dbg !108
  store i64 %add62, ptr %sum2, align 8, !dbg !108
  %65 = load ptr, ptr %buf.addr, align 8, !dbg !110
  %66 = load i64, ptr %o, align 8, !dbg !110
  %add63 = add i64 %66, 4, !dbg !110
  %add64 = add i64 %add63, 2, !dbg !110
  %arrayidx65 = getelementptr inbounds nuw i8, ptr %65, i64 %add64, !dbg !110
  %67 = load i8, ptr %arrayidx65, align 1, !dbg !110
  %conv66 = zext i8 %67 to i64, !dbg !110
  %68 = load i64, ptr %adler.addr, align 8, !dbg !110
  %add67 = add i64 %68, %conv66, !dbg !110
  store i64 %add67, ptr %adler.addr, align 8, !dbg !110
  %69 = load i64, ptr %adler.addr, align 8, !dbg !110
  %70 = load i64, ptr %sum2, align 8, !dbg !110
  %add68 = add i64 %70, %69, !dbg !110
  store i64 %add68, ptr %sum2, align 8, !dbg !110
  %71 = load ptr, ptr %buf.addr, align 8, !dbg !112
  %72 = load i64, ptr %o, align 8, !dbg !112
  %add69 = add i64 %72, 4, !dbg !112
  %add70 = add i64 %add69, 2, !dbg !112
  %add71 = add i64 %add70, 1, !dbg !112
  %arrayidx72 = getelementptr inbounds nuw i8, ptr %71, i64 %add71, !dbg !112
  %73 = load i8, ptr %arrayidx72, align 1, !dbg !112
  %conv73 = zext i8 %73 to i64, !dbg !112
  %74 = load i64, ptr %adler.addr, align 8, !dbg !112
  %add74 = add i64 %74, %conv73, !dbg !112
  store i64 %add74, ptr %adler.addr, align 8, !dbg !112
  %75 = load i64, ptr %adler.addr, align 8, !dbg !112
  %76 = load i64, ptr %sum2, align 8, !dbg !112
  %add75 = add i64 %76, %75, !dbg !112
  store i64 %add75, ptr %sum2, align 8, !dbg !112
  %77 = load ptr, ptr %buf.addr, align 8, !dbg !114
  %78 = load i64, ptr %o, align 8, !dbg !114
  %add76 = add i64 %78, 8, !dbg !114
  %arrayidx77 = getelementptr inbounds nuw i8, ptr %77, i64 %add76, !dbg !114
  %79 = load i8, ptr %arrayidx77, align 1, !dbg !114
  %conv78 = zext i8 %79 to i64, !dbg !114
  %80 = load i64, ptr %adler.addr, align 8, !dbg !114
  %add79 = add i64 %80, %conv78, !dbg !114
  store i64 %add79, ptr %adler.addr, align 8, !dbg !114
  %81 = load i64, ptr %adler.addr, align 8, !dbg !114
  %82 = load i64, ptr %sum2, align 8, !dbg !114
  %add80 = add i64 %82, %81, !dbg !114
  store i64 %add80, ptr %sum2, align 8, !dbg !114
  %83 = load ptr, ptr %buf.addr, align 8, !dbg !116
  %84 = load i64, ptr %o, align 8, !dbg !116
  %add81 = add i64 %84, 8, !dbg !116
  %add82 = add i64 %add81, 1, !dbg !116
  %arrayidx83 = getelementptr inbounds nuw i8, ptr %83, i64 %add82, !dbg !116
  %85 = load i8, ptr %arrayidx83, align 1, !dbg !116
  %conv84 = zext i8 %85 to i64, !dbg !116
  %86 = load i64, ptr %adler.addr, align 8, !dbg !116
  %add85 = add i64 %86, %conv84, !dbg !116
  store i64 %add85, ptr %adler.addr, align 8, !dbg !116
  %87 = load i64, ptr %adler.addr, align 8, !dbg !116
  %88 = load i64, ptr %sum2, align 8, !dbg !116
  %add86 = add i64 %88, %87, !dbg !116
  store i64 %add86, ptr %sum2, align 8, !dbg !116
  %89 = load ptr, ptr %buf.addr, align 8, !dbg !118
  %90 = load i64, ptr %o, align 8, !dbg !118
  %add87 = add i64 %90, 8, !dbg !118
  %add88 = add i64 %add87, 2, !dbg !118
  %arrayidx89 = getelementptr inbounds nuw i8, ptr %89, i64 %add88, !dbg !118
  %91 = load i8, ptr %arrayidx89, align 1, !dbg !118
  %conv90 = zext i8 %91 to i64, !dbg !118
  %92 = load i64, ptr %adler.addr, align 8, !dbg !118
  %add91 = add i64 %92, %conv90, !dbg !118
  store i64 %add91, ptr %adler.addr, align 8, !dbg !118
  %93 = load i64, ptr %adler.addr, align 8, !dbg !118
  %94 = load i64, ptr %sum2, align 8, !dbg !118
  %add92 = add i64 %94, %93, !dbg !118
  store i64 %add92, ptr %sum2, align 8, !dbg !118
  %95 = load ptr, ptr %buf.addr, align 8, !dbg !120
  %96 = load i64, ptr %o, align 8, !dbg !120
  %add93 = add i64 %96, 8, !dbg !120
  %add94 = add i64 %add93, 2, !dbg !120
  %add95 = add i64 %add94, 1, !dbg !120
  %arrayidx96 = getelementptr inbounds nuw i8, ptr %95, i64 %add95, !dbg !120
  %97 = load i8, ptr %arrayidx96, align 1, !dbg !120
  %conv97 = zext i8 %97 to i64, !dbg !120
  %98 = load i64, ptr %adler.addr, align 8, !dbg !120
  %add98 = add i64 %98, %conv97, !dbg !120
  store i64 %add98, ptr %adler.addr, align 8, !dbg !120
  %99 = load i64, ptr %adler.addr, align 8, !dbg !120
  %100 = load i64, ptr %sum2, align 8, !dbg !120
  %add99 = add i64 %100, %99, !dbg !120
  store i64 %add99, ptr %sum2, align 8, !dbg !120
  %101 = load ptr, ptr %buf.addr, align 8, !dbg !122
  %102 = load i64, ptr %o, align 8, !dbg !122
  %add100 = add i64 %102, 8, !dbg !122
  %add101 = add i64 %add100, 4, !dbg !122
  %arrayidx102 = getelementptr inbounds nuw i8, ptr %101, i64 %add101, !dbg !122
  %103 = load i8, ptr %arrayidx102, align 1, !dbg !122
  %conv103 = zext i8 %103 to i64, !dbg !122
  %104 = load i64, ptr %adler.addr, align 8, !dbg !122
  %add104 = add i64 %104, %conv103, !dbg !122
  store i64 %add104, ptr %adler.addr, align 8, !dbg !122
  %105 = load i64, ptr %adler.addr, align 8, !dbg !122
  %106 = load i64, ptr %sum2, align 8, !dbg !122
  %add105 = add i64 %106, %105, !dbg !122
  store i64 %add105, ptr %sum2, align 8, !dbg !122
  %107 = load ptr, ptr %buf.addr, align 8, !dbg !124
  %108 = load i64, ptr %o, align 8, !dbg !124
  %add106 = add i64 %108, 8, !dbg !124
  %add107 = add i64 %add106, 4, !dbg !124
  %add108 = add i64 %add107, 1, !dbg !124
  %arrayidx109 = getelementptr inbounds nuw i8, ptr %107, i64 %add108, !dbg !124
  %109 = load i8, ptr %arrayidx109, align 1, !dbg !124
  %conv110 = zext i8 %109 to i64, !dbg !124
  %110 = load i64, ptr %adler.addr, align 8, !dbg !124
  %add111 = add i64 %110, %conv110, !dbg !124
  store i64 %add111, ptr %adler.addr, align 8, !dbg !124
  %111 = load i64, ptr %adler.addr, align 8, !dbg !124
  %112 = load i64, ptr %sum2, align 8, !dbg !124
  %add112 = add i64 %112, %111, !dbg !124
  store i64 %add112, ptr %sum2, align 8, !dbg !124
  %113 = load ptr, ptr %buf.addr, align 8, !dbg !126
  %114 = load i64, ptr %o, align 8, !dbg !126
  %add113 = add i64 %114, 8, !dbg !126
  %add114 = add i64 %add113, 4, !dbg !126
  %add115 = add i64 %add114, 2, !dbg !126
  %arrayidx116 = getelementptr inbounds nuw i8, ptr %113, i64 %add115, !dbg !126
  %115 = load i8, ptr %arrayidx116, align 1, !dbg !126
  %conv117 = zext i8 %115 to i64, !dbg !126
  %116 = load i64, ptr %adler.addr, align 8, !dbg !126
  %add118 = add i64 %116, %conv117, !dbg !126
  store i64 %add118, ptr %adler.addr, align 8, !dbg !126
  %117 = load i64, ptr %adler.addr, align 8, !dbg !126
  %118 = load i64, ptr %sum2, align 8, !dbg !126
  %add119 = add i64 %118, %117, !dbg !126
  store i64 %add119, ptr %sum2, align 8, !dbg !126
  %119 = load ptr, ptr %buf.addr, align 8, !dbg !128
  %120 = load i64, ptr %o, align 8, !dbg !128
  %add120 = add i64 %120, 8, !dbg !128
  %add121 = add i64 %add120, 4, !dbg !128
  %add122 = add i64 %add121, 2, !dbg !128
  %add123 = add i64 %add122, 1, !dbg !128
  %arrayidx124 = getelementptr inbounds nuw i8, ptr %119, i64 %add123, !dbg !128
  %121 = load i8, ptr %arrayidx124, align 1, !dbg !128
  %conv125 = zext i8 %121 to i64, !dbg !128
  %122 = load i64, ptr %adler.addr, align 8, !dbg !128
  %add126 = add i64 %122, %conv125, !dbg !128
  store i64 %add126, ptr %adler.addr, align 8, !dbg !128
  %123 = load i64, ptr %adler.addr, align 8, !dbg !128
  %124 = load i64, ptr %sum2, align 8, !dbg !128
  %add127 = add i64 %124, %123, !dbg !128
  store i64 %add127, ptr %sum2, align 8, !dbg !128
  %125 = load i64, ptr %o, align 8, !dbg !130
  %add128 = add i64 %125, 16, !dbg !130
  store i64 %add128, ptr %o, align 8, !dbg !130
  br label %do.cond, !dbg !131

do.cond:                                          ; preds = %do.body
  %126 = load i32, ptr %n, align 4, !dbg !132
  %dec129 = add i32 %126, -1, !dbg !132
  store i32 %dec129, ptr %n, align 4, !dbg !132
  %tobool130 = icmp ne i32 %dec129, 0, !dbg !131
  br i1 %tobool130, label %do.body, label %do.end, !dbg !131, !llvm.loop !133

do.end:                                           ; preds = %do.cond
  %127 = load i64, ptr %adler.addr, align 8, !dbg !135
  %rem131 = urem i64 %127, 65521, !dbg !135
  store i64 %rem131, ptr %adler.addr, align 8, !dbg !135
  %128 = load i64, ptr %sum2, align 8, !dbg !136
  %rem132 = urem i64 %128, 65521, !dbg !136
  store i64 %rem132, ptr %sum2, align 8, !dbg !136
  br label %while.cond27, !dbg !90, !llvm.loop !137

while.end133:                                     ; preds = %while.cond27
  %129 = load i64, ptr %len.addr, align 8, !dbg !139
  %tobool134 = icmp ne i64 %129, 0, !dbg !139
  br i1 %tobool134, label %if.then135, label %if.end251, !dbg !139

if.then135:                                       ; preds = %while.end133
  br label %while.cond136, !dbg !141

while.cond136:                                    ; preds = %while.body139, %if.then135
  %130 = load i64, ptr %len.addr, align 8, !dbg !143
  %cmp137 = icmp uge i64 %130, 16, !dbg !144
  br i1 %cmp137, label %while.body139, label %while.end238, !dbg !141

while.body139:                                    ; preds = %while.cond136
  %131 = load i64, ptr %len.addr, align 8, !dbg !145
  %sub140 = sub i64 %131, 16, !dbg !145
  store i64 %sub140, ptr %len.addr, align 8, !dbg !145
  %132 = load ptr, ptr %buf.addr, align 8, !dbg !147
  %133 = load i64, ptr %o, align 8, !dbg !147
  %arrayidx141 = getelementptr inbounds nuw i8, ptr %132, i64 %133, !dbg !147
  %134 = load i8, ptr %arrayidx141, align 1, !dbg !147
  %conv142 = zext i8 %134 to i64, !dbg !147
  %135 = load i64, ptr %adler.addr, align 8, !dbg !147
  %add143 = add i64 %135, %conv142, !dbg !147
  store i64 %add143, ptr %adler.addr, align 8, !dbg !147
  %136 = load i64, ptr %adler.addr, align 8, !dbg !147
  %137 = load i64, ptr %sum2, align 8, !dbg !147
  %add144 = add i64 %137, %136, !dbg !147
  store i64 %add144, ptr %sum2, align 8, !dbg !147
  %138 = load ptr, ptr %buf.addr, align 8, !dbg !149
  %139 = load i64, ptr %o, align 8, !dbg !149
  %add145 = add i64 %139, 1, !dbg !149
  %arrayidx146 = getelementptr inbounds nuw i8, ptr %138, i64 %add145, !dbg !149
  %140 = load i8, ptr %arrayidx146, align 1, !dbg !149
  %conv147 = zext i8 %140 to i64, !dbg !149
  %141 = load i64, ptr %adler.addr, align 8, !dbg !149
  %add148 = add i64 %141, %conv147, !dbg !149
  store i64 %add148, ptr %adler.addr, align 8, !dbg !149
  %142 = load i64, ptr %adler.addr, align 8, !dbg !149
  %143 = load i64, ptr %sum2, align 8, !dbg !149
  %add149 = add i64 %143, %142, !dbg !149
  store i64 %add149, ptr %sum2, align 8, !dbg !149
  %144 = load ptr, ptr %buf.addr, align 8, !dbg !151
  %145 = load i64, ptr %o, align 8, !dbg !151
  %add150 = add i64 %145, 2, !dbg !151
  %arrayidx151 = getelementptr inbounds nuw i8, ptr %144, i64 %add150, !dbg !151
  %146 = load i8, ptr %arrayidx151, align 1, !dbg !151
  %conv152 = zext i8 %146 to i64, !dbg !151
  %147 = load i64, ptr %adler.addr, align 8, !dbg !151
  %add153 = add i64 %147, %conv152, !dbg !151
  store i64 %add153, ptr %adler.addr, align 8, !dbg !151
  %148 = load i64, ptr %adler.addr, align 8, !dbg !151
  %149 = load i64, ptr %sum2, align 8, !dbg !151
  %add154 = add i64 %149, %148, !dbg !151
  store i64 %add154, ptr %sum2, align 8, !dbg !151
  %150 = load ptr, ptr %buf.addr, align 8, !dbg !153
  %151 = load i64, ptr %o, align 8, !dbg !153
  %add155 = add i64 %151, 2, !dbg !153
  %add156 = add i64 %add155, 1, !dbg !153
  %arrayidx157 = getelementptr inbounds nuw i8, ptr %150, i64 %add156, !dbg !153
  %152 = load i8, ptr %arrayidx157, align 1, !dbg !153
  %conv158 = zext i8 %152 to i64, !dbg !153
  %153 = load i64, ptr %adler.addr, align 8, !dbg !153
  %add159 = add i64 %153, %conv158, !dbg !153
  store i64 %add159, ptr %adler.addr, align 8, !dbg !153
  %154 = load i64, ptr %adler.addr, align 8, !dbg !153
  %155 = load i64, ptr %sum2, align 8, !dbg !153
  %add160 = add i64 %155, %154, !dbg !153
  store i64 %add160, ptr %sum2, align 8, !dbg !153
  %156 = load ptr, ptr %buf.addr, align 8, !dbg !155
  %157 = load i64, ptr %o, align 8, !dbg !155
  %add161 = add i64 %157, 4, !dbg !155
  %arrayidx162 = getelementptr inbounds nuw i8, ptr %156, i64 %add161, !dbg !155
  %158 = load i8, ptr %arrayidx162, align 1, !dbg !155
  %conv163 = zext i8 %158 to i64, !dbg !155
  %159 = load i64, ptr %adler.addr, align 8, !dbg !155
  %add164 = add i64 %159, %conv163, !dbg !155
  store i64 %add164, ptr %adler.addr, align 8, !dbg !155
  %160 = load i64, ptr %adler.addr, align 8, !dbg !155
  %161 = load i64, ptr %sum2, align 8, !dbg !155
  %add165 = add i64 %161, %160, !dbg !155
  store i64 %add165, ptr %sum2, align 8, !dbg !155
  %162 = load ptr, ptr %buf.addr, align 8, !dbg !157
  %163 = load i64, ptr %o, align 8, !dbg !157
  %add166 = add i64 %163, 4, !dbg !157
  %add167 = add i64 %add166, 1, !dbg !157
  %arrayidx168 = getelementptr inbounds nuw i8, ptr %162, i64 %add167, !dbg !157
  %164 = load i8, ptr %arrayidx168, align 1, !dbg !157
  %conv169 = zext i8 %164 to i64, !dbg !157
  %165 = load i64, ptr %adler.addr, align 8, !dbg !157
  %add170 = add i64 %165, %conv169, !dbg !157
  store i64 %add170, ptr %adler.addr, align 8, !dbg !157
  %166 = load i64, ptr %adler.addr, align 8, !dbg !157
  %167 = load i64, ptr %sum2, align 8, !dbg !157
  %add171 = add i64 %167, %166, !dbg !157
  store i64 %add171, ptr %sum2, align 8, !dbg !157
  %168 = load ptr, ptr %buf.addr, align 8, !dbg !159
  %169 = load i64, ptr %o, align 8, !dbg !159
  %add172 = add i64 %169, 4, !dbg !159
  %add173 = add i64 %add172, 2, !dbg !159
  %arrayidx174 = getelementptr inbounds nuw i8, ptr %168, i64 %add173, !dbg !159
  %170 = load i8, ptr %arrayidx174, align 1, !dbg !159
  %conv175 = zext i8 %170 to i64, !dbg !159
  %171 = load i64, ptr %adler.addr, align 8, !dbg !159
  %add176 = add i64 %171, %conv175, !dbg !159
  store i64 %add176, ptr %adler.addr, align 8, !dbg !159
  %172 = load i64, ptr %adler.addr, align 8, !dbg !159
  %173 = load i64, ptr %sum2, align 8, !dbg !159
  %add177 = add i64 %173, %172, !dbg !159
  store i64 %add177, ptr %sum2, align 8, !dbg !159
  %174 = load ptr, ptr %buf.addr, align 8, !dbg !161
  %175 = load i64, ptr %o, align 8, !dbg !161
  %add178 = add i64 %175, 4, !dbg !161
  %add179 = add i64 %add178, 2, !dbg !161
  %add180 = add i64 %add179, 1, !dbg !161
  %arrayidx181 = getelementptr inbounds nuw i8, ptr %174, i64 %add180, !dbg !161
  %176 = load i8, ptr %arrayidx181, align 1, !dbg !161
  %conv182 = zext i8 %176 to i64, !dbg !161
  %177 = load i64, ptr %adler.addr, align 8, !dbg !161
  %add183 = add i64 %177, %conv182, !dbg !161
  store i64 %add183, ptr %adler.addr, align 8, !dbg !161
  %178 = load i64, ptr %adler.addr, align 8, !dbg !161
  %179 = load i64, ptr %sum2, align 8, !dbg !161
  %add184 = add i64 %179, %178, !dbg !161
  store i64 %add184, ptr %sum2, align 8, !dbg !161
  %180 = load ptr, ptr %buf.addr, align 8, !dbg !163
  %181 = load i64, ptr %o, align 8, !dbg !163
  %add185 = add i64 %181, 8, !dbg !163
  %arrayidx186 = getelementptr inbounds nuw i8, ptr %180, i64 %add185, !dbg !163
  %182 = load i8, ptr %arrayidx186, align 1, !dbg !163
  %conv187 = zext i8 %182 to i64, !dbg !163
  %183 = load i64, ptr %adler.addr, align 8, !dbg !163
  %add188 = add i64 %183, %conv187, !dbg !163
  store i64 %add188, ptr %adler.addr, align 8, !dbg !163
  %184 = load i64, ptr %adler.addr, align 8, !dbg !163
  %185 = load i64, ptr %sum2, align 8, !dbg !163
  %add189 = add i64 %185, %184, !dbg !163
  store i64 %add189, ptr %sum2, align 8, !dbg !163
  %186 = load ptr, ptr %buf.addr, align 8, !dbg !165
  %187 = load i64, ptr %o, align 8, !dbg !165
  %add190 = add i64 %187, 8, !dbg !165
  %add191 = add i64 %add190, 1, !dbg !165
  %arrayidx192 = getelementptr inbounds nuw i8, ptr %186, i64 %add191, !dbg !165
  %188 = load i8, ptr %arrayidx192, align 1, !dbg !165
  %conv193 = zext i8 %188 to i64, !dbg !165
  %189 = load i64, ptr %adler.addr, align 8, !dbg !165
  %add194 = add i64 %189, %conv193, !dbg !165
  store i64 %add194, ptr %adler.addr, align 8, !dbg !165
  %190 = load i64, ptr %adler.addr, align 8, !dbg !165
  %191 = load i64, ptr %sum2, align 8, !dbg !165
  %add195 = add i64 %191, %190, !dbg !165
  store i64 %add195, ptr %sum2, align 8, !dbg !165
  %192 = load ptr, ptr %buf.addr, align 8, !dbg !167
  %193 = load i64, ptr %o, align 8, !dbg !167
  %add196 = add i64 %193, 8, !dbg !167
  %add197 = add i64 %add196, 2, !dbg !167
  %arrayidx198 = getelementptr inbounds nuw i8, ptr %192, i64 %add197, !dbg !167
  %194 = load i8, ptr %arrayidx198, align 1, !dbg !167
  %conv199 = zext i8 %194 to i64, !dbg !167
  %195 = load i64, ptr %adler.addr, align 8, !dbg !167
  %add200 = add i64 %195, %conv199, !dbg !167
  store i64 %add200, ptr %adler.addr, align 8, !dbg !167
  %196 = load i64, ptr %adler.addr, align 8, !dbg !167
  %197 = load i64, ptr %sum2, align 8, !dbg !167
  %add201 = add i64 %197, %196, !dbg !167
  store i64 %add201, ptr %sum2, align 8, !dbg !167
  %198 = load ptr, ptr %buf.addr, align 8, !dbg !169
  %199 = load i64, ptr %o, align 8, !dbg !169
  %add202 = add i64 %199, 8, !dbg !169
  %add203 = add i64 %add202, 2, !dbg !169
  %add204 = add i64 %add203, 1, !dbg !169
  %arrayidx205 = getelementptr inbounds nuw i8, ptr %198, i64 %add204, !dbg !169
  %200 = load i8, ptr %arrayidx205, align 1, !dbg !169
  %conv206 = zext i8 %200 to i64, !dbg !169
  %201 = load i64, ptr %adler.addr, align 8, !dbg !169
  %add207 = add i64 %201, %conv206, !dbg !169
  store i64 %add207, ptr %adler.addr, align 8, !dbg !169
  %202 = load i64, ptr %adler.addr, align 8, !dbg !169
  %203 = load i64, ptr %sum2, align 8, !dbg !169
  %add208 = add i64 %203, %202, !dbg !169
  store i64 %add208, ptr %sum2, align 8, !dbg !169
  %204 = load ptr, ptr %buf.addr, align 8, !dbg !171
  %205 = load i64, ptr %o, align 8, !dbg !171
  %add209 = add i64 %205, 8, !dbg !171
  %add210 = add i64 %add209, 4, !dbg !171
  %arrayidx211 = getelementptr inbounds nuw i8, ptr %204, i64 %add210, !dbg !171
  %206 = load i8, ptr %arrayidx211, align 1, !dbg !171
  %conv212 = zext i8 %206 to i64, !dbg !171
  %207 = load i64, ptr %adler.addr, align 8, !dbg !171
  %add213 = add i64 %207, %conv212, !dbg !171
  store i64 %add213, ptr %adler.addr, align 8, !dbg !171
  %208 = load i64, ptr %adler.addr, align 8, !dbg !171
  %209 = load i64, ptr %sum2, align 8, !dbg !171
  %add214 = add i64 %209, %208, !dbg !171
  store i64 %add214, ptr %sum2, align 8, !dbg !171
  %210 = load ptr, ptr %buf.addr, align 8, !dbg !173
  %211 = load i64, ptr %o, align 8, !dbg !173
  %add215 = add i64 %211, 8, !dbg !173
  %add216 = add i64 %add215, 4, !dbg !173
  %add217 = add i64 %add216, 1, !dbg !173
  %arrayidx218 = getelementptr inbounds nuw i8, ptr %210, i64 %add217, !dbg !173
  %212 = load i8, ptr %arrayidx218, align 1, !dbg !173
  %conv219 = zext i8 %212 to i64, !dbg !173
  %213 = load i64, ptr %adler.addr, align 8, !dbg !173
  %add220 = add i64 %213, %conv219, !dbg !173
  store i64 %add220, ptr %adler.addr, align 8, !dbg !173
  %214 = load i64, ptr %adler.addr, align 8, !dbg !173
  %215 = load i64, ptr %sum2, align 8, !dbg !173
  %add221 = add i64 %215, %214, !dbg !173
  store i64 %add221, ptr %sum2, align 8, !dbg !173
  %216 = load ptr, ptr %buf.addr, align 8, !dbg !175
  %217 = load i64, ptr %o, align 8, !dbg !175
  %add222 = add i64 %217, 8, !dbg !175
  %add223 = add i64 %add222, 4, !dbg !175
  %add224 = add i64 %add223, 2, !dbg !175
  %arrayidx225 = getelementptr inbounds nuw i8, ptr %216, i64 %add224, !dbg !175
  %218 = load i8, ptr %arrayidx225, align 1, !dbg !175
  %conv226 = zext i8 %218 to i64, !dbg !175
  %219 = load i64, ptr %adler.addr, align 8, !dbg !175
  %add227 = add i64 %219, %conv226, !dbg !175
  store i64 %add227, ptr %adler.addr, align 8, !dbg !175
  %220 = load i64, ptr %adler.addr, align 8, !dbg !175
  %221 = load i64, ptr %sum2, align 8, !dbg !175
  %add228 = add i64 %221, %220, !dbg !175
  store i64 %add228, ptr %sum2, align 8, !dbg !175
  %222 = load ptr, ptr %buf.addr, align 8, !dbg !177
  %223 = load i64, ptr %o, align 8, !dbg !177
  %add229 = add i64 %223, 8, !dbg !177
  %add230 = add i64 %add229, 4, !dbg !177
  %add231 = add i64 %add230, 2, !dbg !177
  %add232 = add i64 %add231, 1, !dbg !177
  %arrayidx233 = getelementptr inbounds nuw i8, ptr %222, i64 %add232, !dbg !177
  %224 = load i8, ptr %arrayidx233, align 1, !dbg !177
  %conv234 = zext i8 %224 to i64, !dbg !177
  %225 = load i64, ptr %adler.addr, align 8, !dbg !177
  %add235 = add i64 %225, %conv234, !dbg !177
  store i64 %add235, ptr %adler.addr, align 8, !dbg !177
  %226 = load i64, ptr %adler.addr, align 8, !dbg !177
  %227 = load i64, ptr %sum2, align 8, !dbg !177
  %add236 = add i64 %227, %226, !dbg !177
  store i64 %add236, ptr %sum2, align 8, !dbg !177
  %228 = load i64, ptr %o, align 8, !dbg !179
  %add237 = add i64 %228, 16, !dbg !179
  store i64 %add237, ptr %o, align 8, !dbg !179
  br label %while.cond136, !dbg !141, !llvm.loop !180

while.end238:                                     ; preds = %while.cond136
  br label %while.cond239, !dbg !182

while.cond239:                                    ; preds = %while.body242, %while.end238
  %229 = load i64, ptr %len.addr, align 8, !dbg !183
  %dec240 = add i64 %229, -1, !dbg !183
  store i64 %dec240, ptr %len.addr, align 8, !dbg !183
  %tobool241 = icmp ne i64 %229, 0, !dbg !182
  br i1 %tobool241, label %while.body242, label %while.end248, !dbg !182

while.body242:                                    ; preds = %while.cond239
  %230 = load ptr, ptr %buf.addr, align 8, !dbg !184
  %231 = load i64, ptr %o, align 8, !dbg !186
  %inc243 = add i64 %231, 1, !dbg !186
  store i64 %inc243, ptr %o, align 8, !dbg !186
  %arrayidx244 = getelementptr inbounds nuw i8, ptr %230, i64 %231, !dbg !184
  %232 = load i8, ptr %arrayidx244, align 1, !dbg !184
  %conv245 = zext i8 %232 to i64, !dbg !184
  %233 = load i64, ptr %adler.addr, align 8, !dbg !187
  %add246 = add i64 %233, %conv245, !dbg !187
  store i64 %add246, ptr %adler.addr, align 8, !dbg !187
  %234 = load i64, ptr %adler.addr, align 8, !dbg !188
  %235 = load i64, ptr %sum2, align 8, !dbg !189
  %add247 = add i64 %235, %234, !dbg !189
  store i64 %add247, ptr %sum2, align 8, !dbg !189
  br label %while.cond239, !dbg !182, !llvm.loop !190

while.end248:                                     ; preds = %while.cond239
  %236 = load i64, ptr %adler.addr, align 8, !dbg !192
  %rem249 = urem i64 %236, 65521, !dbg !192
  store i64 %rem249, ptr %adler.addr, align 8, !dbg !192
  %237 = load i64, ptr %sum2, align 8, !dbg !193
  %rem250 = urem i64 %237, 65521, !dbg !193
  store i64 %rem250, ptr %sum2, align 8, !dbg !193
  br label %if.end251, !dbg !194

if.end251:                                        ; preds = %while.end248, %while.end133
  %238 = load i64, ptr %adler.addr, align 8, !dbg !195
  %239 = load i64, ptr %sum2, align 8, !dbg !196
  %shl252 = shl i64 %239, 16, !dbg !197
  %or253 = or i64 %238, %shl252, !dbg !198
  store i64 %or253, ptr %retval, align 8, !dbg !199
  br label %return, !dbg !199

return:                                           ; preds = %if.end251, %if.end23, %if.end10
  %240 = load i64, ptr %retval, align 8, !dbg !200
  ret i64 %240, !dbg !200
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
!8 = !DIFile(filename: "adler32_z_V2.c", directory: ".", checksumkind: CSK_MD5, checksum: "1ebf968ac4587764f8e7d83cca06faa4")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "adler32_z", scope: !8, file: !8, line: 24, type: !11, scopeLine: 24, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !22)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !15, !19}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "uLong", file: !8, line: 4, baseType: !14)
!14 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !17)
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "Bytef", file: !8, line: 5, baseType: !18)
!18 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!19 = !DIDerivedType(tag: DW_TAG_typedef, name: "z_size_t", file: !8, line: 6, baseType: !20)
!20 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !21, line: 18, baseType: !14)
!21 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!22 = !{}
!23 = !DILocalVariable(name: "adler", arg: 1, scope: !10, file: !8, line: 24, type: !13)
!24 = !DILocation(line: 24, column: 31, scope: !10)
!25 = !DILocalVariable(name: "buf", arg: 2, scope: !10, file: !8, line: 24, type: !15)
!26 = !DILocation(line: 24, column: 51, scope: !10)
!27 = !DILocalVariable(name: "len", arg: 3, scope: !10, file: !8, line: 24, type: !19)
!28 = !DILocation(line: 24, column: 65, scope: !10)
!29 = !DILocalVariable(name: "sum2", scope: !10, file: !8, line: 25, type: !14)
!30 = !DILocation(line: 25, column: 19, scope: !10)
!31 = !DILocalVariable(name: "n", scope: !10, file: !8, line: 26, type: !32)
!32 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!33 = !DILocation(line: 26, column: 14, scope: !10)
!34 = !DILocalVariable(name: "o", scope: !10, file: !8, line: 27, type: !19)
!35 = !DILocation(line: 27, column: 14, scope: !10)
!36 = !DILocation(line: 29, column: 13, scope: !10)
!37 = !DILocation(line: 29, column: 19, scope: !10)
!38 = !DILocation(line: 29, column: 26, scope: !10)
!39 = !DILocation(line: 29, column: 10, scope: !10)
!40 = !DILocation(line: 30, column: 11, scope: !10)
!41 = !DILocation(line: 32, column: 9, scope: !42)
!42 = distinct !DILexicalBlock(scope: !10, file: !8, line: 32, column: 9)
!43 = !DILocation(line: 32, column: 13, scope: !42)
!44 = !DILocation(line: 33, column: 18, scope: !45)
!45 = distinct !DILexicalBlock(scope: !42, file: !8, line: 32, column: 19)
!46 = !DILocation(line: 33, column: 15, scope: !45)
!47 = !DILocation(line: 34, column: 13, scope: !48)
!48 = distinct !DILexicalBlock(scope: !45, file: !8, line: 34, column: 13)
!49 = !DILocation(line: 34, column: 19, scope: !48)
!50 = !DILocation(line: 35, column: 19, scope: !48)
!51 = !DILocation(line: 35, column: 13, scope: !48)
!52 = !DILocation(line: 36, column: 17, scope: !45)
!53 = !DILocation(line: 36, column: 14, scope: !45)
!54 = !DILocation(line: 37, column: 13, scope: !55)
!55 = distinct !DILexicalBlock(scope: !45, file: !8, line: 37, column: 13)
!56 = !DILocation(line: 37, column: 18, scope: !55)
!57 = !DILocation(line: 38, column: 18, scope: !55)
!58 = !DILocation(line: 38, column: 13, scope: !55)
!59 = !DILocation(line: 39, column: 16, scope: !45)
!60 = !DILocation(line: 39, column: 25, scope: !45)
!61 = !DILocation(line: 39, column: 30, scope: !45)
!62 = !DILocation(line: 39, column: 22, scope: !45)
!63 = !DILocation(line: 39, column: 9, scope: !45)
!64 = !DILocation(line: 42, column: 9, scope: !65)
!65 = distinct !DILexicalBlock(scope: !10, file: !8, line: 42, column: 9)
!66 = !DILocation(line: 42, column: 13, scope: !65)
!67 = !DILocation(line: 43, column: 9, scope: !68)
!68 = distinct !DILexicalBlock(scope: !65, file: !8, line: 42, column: 19)
!69 = !DILocation(line: 43, column: 19, scope: !68)
!70 = !DILocation(line: 44, column: 22, scope: !71)
!71 = distinct !DILexicalBlock(scope: !68, file: !8, line: 43, column: 23)
!72 = !DILocation(line: 44, column: 27, scope: !71)
!73 = !DILocation(line: 44, column: 19, scope: !71)
!74 = !DILocation(line: 45, column: 21, scope: !71)
!75 = !DILocation(line: 45, column: 18, scope: !71)
!76 = distinct !{!76, !67, !77, !78}
!77 = !DILocation(line: 46, column: 9, scope: !68)
!78 = !{!"llvm.loop.mustprogress"}
!79 = !DILocation(line: 47, column: 13, scope: !80)
!80 = distinct !DILexicalBlock(scope: !68, file: !8, line: 47, column: 13)
!81 = !DILocation(line: 47, column: 19, scope: !80)
!82 = !DILocation(line: 48, column: 19, scope: !80)
!83 = !DILocation(line: 48, column: 13, scope: !80)
!84 = !DILocation(line: 49, column: 9, scope: !68)
!85 = !DILocation(line: 50, column: 16, scope: !68)
!86 = !DILocation(line: 50, column: 25, scope: !68)
!87 = !DILocation(line: 50, column: 30, scope: !68)
!88 = !DILocation(line: 50, column: 22, scope: !68)
!89 = !DILocation(line: 50, column: 9, scope: !68)
!90 = !DILocation(line: 53, column: 5, scope: !10)
!91 = !DILocation(line: 53, column: 12, scope: !10)
!92 = !DILocation(line: 53, column: 16, scope: !10)
!93 = !DILocation(line: 54, column: 13, scope: !94)
!94 = distinct !DILexicalBlock(scope: !10, file: !8, line: 53, column: 25)
!95 = !DILocation(line: 55, column: 11, scope: !94)
!96 = !DILocation(line: 56, column: 9, scope: !94)
!97 = !DILocation(line: 57, column: 13, scope: !98)
!98 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!99 = distinct !DILexicalBlock(scope: !94, file: !8, line: 56, column: 12)
!100 = !DILocation(line: 57, column: 13, scope: !101)
!101 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!102 = !DILocation(line: 57, column: 13, scope: !103)
!103 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!104 = !DILocation(line: 57, column: 13, scope: !105)
!105 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!106 = !DILocation(line: 57, column: 13, scope: !107)
!107 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!108 = !DILocation(line: 57, column: 13, scope: !109)
!109 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!110 = !DILocation(line: 57, column: 13, scope: !111)
!111 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!112 = !DILocation(line: 57, column: 13, scope: !113)
!113 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!114 = !DILocation(line: 57, column: 13, scope: !115)
!115 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!116 = !DILocation(line: 57, column: 13, scope: !117)
!117 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!118 = !DILocation(line: 57, column: 13, scope: !119)
!119 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!120 = !DILocation(line: 57, column: 13, scope: !121)
!121 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!122 = !DILocation(line: 57, column: 13, scope: !123)
!123 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!124 = !DILocation(line: 57, column: 13, scope: !125)
!125 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!126 = !DILocation(line: 57, column: 13, scope: !127)
!127 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!128 = !DILocation(line: 57, column: 13, scope: !129)
!129 = distinct !DILexicalBlock(scope: !99, file: !8, line: 57, column: 13)
!130 = !DILocation(line: 58, column: 15, scope: !99)
!131 = !DILocation(line: 59, column: 9, scope: !99)
!132 = !DILocation(line: 59, column: 18, scope: !94)
!133 = distinct !{!133, !96, !134, !78}
!134 = !DILocation(line: 59, column: 21, scope: !94)
!135 = !DILocation(line: 60, column: 9, scope: !94)
!136 = !DILocation(line: 61, column: 9, scope: !94)
!137 = distinct !{!137, !90, !138, !78}
!138 = !DILocation(line: 62, column: 5, scope: !10)
!139 = !DILocation(line: 64, column: 9, scope: !140)
!140 = distinct !DILexicalBlock(scope: !10, file: !8, line: 64, column: 9)
!141 = !DILocation(line: 65, column: 9, scope: !142)
!142 = distinct !DILexicalBlock(scope: !140, file: !8, line: 64, column: 14)
!143 = !DILocation(line: 65, column: 16, scope: !142)
!144 = !DILocation(line: 65, column: 20, scope: !142)
!145 = !DILocation(line: 66, column: 17, scope: !146)
!146 = distinct !DILexicalBlock(scope: !142, file: !8, line: 65, column: 27)
!147 = !DILocation(line: 67, column: 13, scope: !148)
!148 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!149 = !DILocation(line: 67, column: 13, scope: !150)
!150 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!151 = !DILocation(line: 67, column: 13, scope: !152)
!152 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!153 = !DILocation(line: 67, column: 13, scope: !154)
!154 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!155 = !DILocation(line: 67, column: 13, scope: !156)
!156 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!157 = !DILocation(line: 67, column: 13, scope: !158)
!158 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!159 = !DILocation(line: 67, column: 13, scope: !160)
!160 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!161 = !DILocation(line: 67, column: 13, scope: !162)
!162 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!163 = !DILocation(line: 67, column: 13, scope: !164)
!164 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!165 = !DILocation(line: 67, column: 13, scope: !166)
!166 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!167 = !DILocation(line: 67, column: 13, scope: !168)
!168 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!169 = !DILocation(line: 67, column: 13, scope: !170)
!170 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!171 = !DILocation(line: 67, column: 13, scope: !172)
!172 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!173 = !DILocation(line: 67, column: 13, scope: !174)
!174 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!175 = !DILocation(line: 67, column: 13, scope: !176)
!176 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!177 = !DILocation(line: 67, column: 13, scope: !178)
!178 = distinct !DILexicalBlock(scope: !146, file: !8, line: 67, column: 13)
!179 = !DILocation(line: 68, column: 15, scope: !146)
!180 = distinct !{!180, !141, !181, !78}
!181 = !DILocation(line: 69, column: 9, scope: !142)
!182 = !DILocation(line: 70, column: 9, scope: !142)
!183 = !DILocation(line: 70, column: 19, scope: !142)
!184 = !DILocation(line: 71, column: 22, scope: !185)
!185 = distinct !DILexicalBlock(scope: !142, file: !8, line: 70, column: 23)
!186 = !DILocation(line: 71, column: 27, scope: !185)
!187 = !DILocation(line: 71, column: 19, scope: !185)
!188 = !DILocation(line: 72, column: 21, scope: !185)
!189 = !DILocation(line: 72, column: 18, scope: !185)
!190 = distinct !{!190, !182, !191, !78}
!191 = !DILocation(line: 73, column: 9, scope: !142)
!192 = !DILocation(line: 74, column: 9, scope: !142)
!193 = !DILocation(line: 75, column: 9, scope: !142)
!194 = !DILocation(line: 76, column: 5, scope: !142)
!195 = !DILocation(line: 78, column: 12, scope: !10)
!196 = !DILocation(line: 78, column: 21, scope: !10)
!197 = !DILocation(line: 78, column: 26, scope: !10)
!198 = !DILocation(line: 78, column: 18, scope: !10)
!199 = !DILocation(line: 78, column: 5, scope: !10)
!200 = !DILocation(line: 79, column: 1, scope: !10)
