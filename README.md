# گواهی‌گذاری محلی برای گراف‌های بدون مینور K5

گردآورندگان **Iliya Ravesh** و **[Ali Tavakoli](https://github.com/Alii-Tavakolii)**. مسئول مکاتبات: **Iliya Ravesh**

**مشارکت ابزار هوش مصنوعی.** از ChatGPT، محصول [OpenAI](https://github.com/openai)، برای بازبینی متن برهان، توسعهٔ اثبات‌های Lean و اجرای وارسی استفاده شد.

قضیهٔ `K5Audit.Local.logarithmicK5PLS` در فایل
`external-wagner/UnifiedK5.lean` ثابت می‌کند که برای گراف‌های سادهٔ متناهی، یک گواهی‌سنج قطعی یک‌دوره‌ای برای نبود مینور $K_5$ وجود دارد. برای هر کران چندجمله‌ایِ ثابت روی شناسه‌ها، طول گواهی هر رأس در ورودی‌های مجاز $O(\log(n+1))$ است. جهت صحت روی گواهی‌های بیتی با طول دلخواه برقرار است. تعریف کامل گزاره در `MainTarget.lean` آمده است.

## بازتولید اثبات

با Bash، Git، Python 3 و Elan این دستور را از پوشهٔ `K5` اجرا کنید.

```sh
bash external-wagner/check.sh --unified
```

این دستور از Lean **4.35.0-rc3** و نسخهٔ قفل‌شدهٔ mathlib استفاده می‌کند. نسخهٔ مورد استفاده از فرمال‌سازی واگنر اثر **Juan Pablo Traverso Gianini** به شناسهٔ
`5b262124ae6c99661cf1e75bd0351cc7faab80c5` قفل شده است. برنامه وابستگی‌ها را می‌سازد و خروجی `#print axioms` را برای نام کامل قضیهٔ نهایی بررسی می‌کند. این بررسی فقط `propext`، `Classical.choice` و `Quot.sound` را می‌پذیرد. گزارش ساخت در `external-wagner/lean-unified-build.log` است.

ساخت قدیمی با `lake build K5AuditProofs` و Lean 4.19.0 برای بخش اصلی گواهی‌سنج در دسترس است. برای بازتولید قضیهٔ نهایی از دستور یکپارچهٔ بالا استفاده کنید. آزمون متناهی `python3 check_finite.py` به NetworkX نیاز دارد.

## مسیر اثبات

| گام | فایل‌های اصلی |
| --- | --- |
| وجود تجزیهٔ اولیه، شکستن مؤلفه‌ها و جایگزینی کیسه‌ها | `WagnerObstructionSource.lean`، `WagnerInput.lean`، `ChordReplacement.lean`، `RepairIteration.lean` |
| چسباندن تورسوهای مسطح | `TriangleCoreGlue.lean`، `TriangleFacial.lean`، `FacialTriangleGlue.lean`، `TriangleClosure.lean` |
| درخت پوشا، ترتیب یال‌ها و نبود تقاطع | `ContourSpanningTree.lean`، `ContourLinearization.lean`، `ContourProjection.lean` |
| پیمایش بسته، ترتیب فرزندان و جایگاه‌های رسم | `ContourTransitions.lean`، `EulerTreeCut.lean`، `EulerTreeIntervals.lean`، `ContourExtraction.lean` |
| ساخت گواهی کوتاه و صحت گواهی‌سنج | `PlanarFromDrawing.lean`، `RotationDegree.lean`، `TourAssembly.lean`، `UnifiedK5.lean` |

`Manuscript.tex` متن مقاله است. گزارش ساخت محدودهٔ اثبات ماشینی را مشخص می‌کند. این نسخه گزارش داوری مستقل ندارد.
