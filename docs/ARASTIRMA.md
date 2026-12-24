# Araştırma: Rattle ve "rattle-anything" repoları

21 Aralık 2026, 24 Aralık'ta güncellendi. Rattle'ın incelenen sürümü: `3237c14`. Repoların kodunu çalıştırmadım; bulgular README, belge, kaynak kod ve issue'lardan geliyor.

## Kısa sonuç

- "Rattle anything" adında en az 10 repo var. Çoğu aynı şeyi yapıyor: orijinali kaydet, **portu elle yaz**, kayıtları karşılaştır.
- Çoğunun zayıflığı **sözleşme**. Kanıt var ama kanıtlanan şey fonksiyonun tamamı değil. spenservalerga/Rattle-Anything bunun istisnası.
- Bizim farkımız: sözleşmeyi, portu ve döngü değişmezini kaynak koddan otomatik çıkarmak. Sözleşme her zaman `result ≡ model(girdiler)`.

## Ana repo: anthropics/rattle

17 Aralık 2026'da çıktı, yaklaşık 28.300 yıldızı var. Rust benzeri bir dil; fonksiyonlar `requires` / `ensures` ile sözleşme taşıyor ve derleyici bunları makine koduna kadar kanıtlıyor. "Bakımı yapılmıyor, katkı kabul edilmiyor" diyor ve issue'lar kapalı.

Bizi bağlayan noktalar:

| Konu | Durum |
|---|---|
| Kurulum | Derleyiciyi kaynaktan kurmak 4–6 saat ve 32 GB RAM istiyor. Hazır resmî sürüm yok. |
| Platform | Yalnızca x86-64 Linux (AVX2). |
| AnTT | Kanıt denetleyicisi ayrı derlenebiliyor. Burada Docker'da 5 dakika sürdü. |
| Zayıf sözleşme | Belgeler uyarıyor: bir sözleşme göründüğünden azını söyleyebilir ve derleyici uyarmaz. |
| Güven sınırı | Kaynak → MIR çevirisi kanıtlı değil. Bu yüzden kanıttan sonra da çalıştırıp karşılaştırmak gerekiyor. |

README'deki açık sorulardan ikisi doğrudan bizim alanımız: sözleşmeler nasıl okunur olur, ve Rattle mevcut kod tabanlarına nasıl adım adım girer.

## Aynı adlı repolar

| Repo | Yıldız | Ne yapıyor | Eksik |
|---|---:|---|---|
| fatihuzuntas/rattle-anything | 42 | En olgunu. Kayıt, sözleşme önerisi, gerçek Rattle kanıtı, hile denetimleri | Port elle yazılıyor. Yalnızca `u8`–`u64` ve `bool`, en çok 3 parametre; liste yok. Her rapor "not proved: equivalence with the original" diye bitiyor |
| spenservalerga/Rattle-Anything | 0 | 22 Aralık'ta çıktı, en güçlüsü. Tam sözleşme (`result ≡ specs.f x y`) ve CI'da gerçek kanıt; README'sine göre 24 fonksiyon | Model ve döngü değişmezlerini kullanıcı ya da ajan yazıyor |
| remedialchaos/rattle-anything | 1 | Ciddi mühendislik; `clamp_i32` ve `count_byte` için gerçek Rattle kanıtı | README'si "rastgele kodu çevirmez" diyor. Belgeler çok uzun |
| gokulanand-art/rattle-anything | 0 | Python ve TypeScript, 25 araçlı MCP sunucusu | "It translates no code". 2 fonksiyon kanıtlı; döngü, liste ve metin için kanıt yok |
| akari-sora/rattle-anything-oss | 0 | 10 fonksiyonda 2.040 / 2.040 kayıt eşleşmiş | Bellek güvenliği kanıtlı, işlevsel sözleşme yok |
| KotalaKishanReddy/rattle-anything | 0 | CLI ve MCP | Kendi README'sine göre hiç gerçek Rattle derlemesi yapılmamış |
| jhon-hub-work/Rattle-anything | 0 | rust-anything'in çatalı | README hâlâ Rust portlarını anlatıyor |
| onurduyar, gsing120, rvoidex7, boracomet | 0–1 | Plan, iskelet veya boş | Kullanılabilir araç yok |

## Yakın projeler

| Repo | Neden önemli |
|---|---|
| erkamyaman/rust-anything (17.800 yıldız) | Fikrin kaynağı; Kasım 2026'da çıktı |
| ducks/rewrite-in-rattle | Sözleşmeleri bizimki gibi tam (`result ≡ specs.run x`), ama model elle yazılıyor ve Rattle portları doğrulanmamış |
| audreyt/bend2rattle | Otomatik çeviri yapıyor, ama kaynağı Bend 2 |
| Anveio/typescript-rattle | TypeScript'ten adım adım geçiş; sözleşmeyi kullanıcı yazıyor |
| cykaan/rust2rattle | Rust crate'lerini Rattle'ın kabul edeceği hâle getiriyor; işlevsel sözleşme üretmiyor |
| notrabbits/rattle-couplet | Bir sözleşmenin tek sonuca izin verip vermediğini denetliyor; bizimle birlikte kullanılabilir |
| Se9uencer/does-it-work-on-rattle | En çok indirilen 100 Rust kütüphanesinden 11'i Rattle'da çalışıyor |

## Hata nerede: somut örnek

Lider reponun kanıtlanmış `div` örneği:

```
requires { y ≢ 0 }
ensures { result ≤ x }
```

Her zaman `0` döndüren bir port da bu sözleşmeyi sağlar. Araç bunu kanıtla değil, kayıtları karşılaştırarak yakalıyor. `u8` için 65.536 girdinin hepsi denenebiliyor, `u64` için denenemez.

Bizde aynı fonksiyonun sözleşmesi `result ≡ div_model x y`. Yanlış cevap veren hiçbir port bunu sağlayamaz.

## Bizim yaklaşım

1. Python fonksiyonunu oku. Sadık çeviremeyeceğin her şeyi satır numarası ve nedeniyle **reddet**.
2. Aynı ara temsilden AnTT modelini, Rattle portunu ve döngü değişmezini üret.
3. Taşma, negatif sonuç ve sıfıra bölmeyi önceden ele. Gereken sınırı sözleşmeye yaz ve raporda göster.
4. Modeli orijinalle karşılaştır. Model metnini AnTT'nin çekirdeğine de hesaplat ve yanlış cevabı reddettiğini gör.
5. Port = model kısmını Rattle'a kanıtlat. 24 Aralık'ta 16 örneğin 16'sında başarılı oldu.

## Bugünkü kanıtlar

- 15 örnek fonksiyonun hepsinde model, port ve orijinal aynı cevabı veriyor. `bsd_checksum` dışındaki 14 modeli AnTT de doğruladı.
- 2.400 rastgele fonksiyondan 2.232'si çevrildi (1.018'i döngülü), kalanı reddedildi. Beş tohumda port rustc ile denendi; altıncı tohumda model, 60 fonksiyon için AnTT ile de denendi. Fark çıkmadı.
- Fuzz testi geliştirme sırasında iki gerçek hata buldu (dar kelime seçimi, türsüz sabitler). İkisi de düzeltildi.
- Bilerek yerleştirilen 4 hatanın 4'ünü testler yakaladı.
- **Rattle'ın gerçek derleyicisi 16 portun hepsini sözleşmenin izin verdiği tüm girdiler için kanıtladı** (24 Aralık, GitHub Actions). Bunlardan biri `y != 0` sınırıyla `div`. Aynı iş artık herkesin kendi dosyasıyla kullanabileceği bir GitHub Action. Elle kanıt eklenmedi. `fnv1a` ve `bsd_checksum` ilk denemede takıldı; üretici `^` ve `|` için birer sınır lemması yazmaya başlayınca geçtiler. Portların gizli hata eklenmiş hâllerini de reddetti.
- AnTT, `adler32` değişmezinin korunduğunu ve `average` toplamının taşmadığını tüm girdiler için kabul etti. Bu, Rattle'ın üreteceği hedeflerin elle yazılmış bir benzeri; yerine geçmez.
- **`while`:** Rattle, seçtiğimiz `while` örneklerinin hepsini kanıtladı; döngünün bittiğini de. Rastgele üretilmiş 16 `while` fonksiyonunun [14'ünü kanıtladı](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51577449214), ikisinde `turns-preserved` hedefi açık kaldı. İkisi de `|` ve bölme dolu uzun fonksiyonlar.

## Bilinmeyenler

- Python → model çevirisi kanıtlı değil, test ediliyor.

## Sıradaki adımlar

1. Döngü içinde `return` ve `break`, sonra işaretli tamsayılar.
2. Rust ve TypeScript kaynakları; ara temsil buna uygun.
3. Kodlama ajanları için skill ve MCP; rakiplerin çoğunda var.
