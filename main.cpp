// ============================================================
// ДЗ1, вариант 30: база + пункт А
// ============================================================
//
// ЗАПУСК (режим выбирается первым аргументом):
//   ./solution --impl hash|bst|tree IN OUT
//   ./solution --impl hash --hash h31|h31seed:<s>|randpoly:<b> IN OUT
//   ./solution gen_collisions N [seed]
//   ./solution bench
//   ./solution bench_hash_rand
//   ./solution test_random_vs_stdmap
//   ./solution test_hash_tombs
//   ./solution test_bst_deep
//
// Хеш-таблица — из модуля "hash.h" (линейное пробирование).
// ============================================================

#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <cstdio>
#include <string>
#include <string_view>
#include <vector>
#include <functional>
#include <memory>
#include <algorithm>
#include <utility>
#include <charconv>
#include <random>
#include <fstream>
#include <iostream>
#include <iterator>
#include <chrono>
#include <map>

#include "hash.h"

using namespace std;
using Clock =chrono::steady_clock;

// база: хеш-функция ДЗ1
uint64_t hesh31(string_view s) {
    uint32_t h = 0;
    for (unsigned char c : s) h = h * 31u + c;
    return h;
}

// пункт А: наивная рандомизация (контрпример)
uint64_t hesh31_s_seed(string_view s, uint32_t seed) {
    uint32_t h = seed;
    for (unsigned char c : s) h = h * 31u + c;
    return h;
}

// пункт А: настоящая рандомизация, полином mod 2^61-1
static constexpr uint64_t MOD61 = (1ull << 61) - 1;

static inline uint64_t mul_mod61(uint64_t a, uint64_t b) {
    unsigned __int128 t = (unsigned __int128)a * b;
    uint64_t lo = (uint64_t)(t & MOD61);
    uint64_t hi = (uint64_t)(t >> 61);
    uint64_t r = lo + hi;
    if (r >= MOD61) r -= MOD61;
    return r;
}
static inline uint64_t add_mod61(uint64_t a, uint64_t b) {
    uint64_t r = a + b;
    if (r >= MOD61) r -= MOD61;
    return r;
}

class RandPolyHash {
public:
    explicit RandPolyHash(uint64_t base) : a_(base % MOD61) { if (a_ < 2) a_ = 2; }
    uint64_t operator()(string_view s) const {
        uint64_t h = 0;
        for (unsigned char c : s) h = add_mod61(mul_mod61(h, a_), c);
        return h;
    }
    uint64_t base() const { return a_; }
private:
    uint64_t a_;
};

inline uint64_t random_base() {
    random_device rd;
    uint64_t x = ((uint64_t)rd() << 32) ^ rd();
    return 2 + (x % (MOD61 - 3));
}

// обёртка: сравнение «строго меньше» (используется в BST, КЧ и бенчмарке)
bool klyuch_menshe(string_view a, string_view b) { return sravnit_klyuchi(a, b) < 0; }


// BST (двоичное дерево поиска)

class DerevoPoiska : public ISlovar {
    struct Uzel {
        Klyuch klyuch; Znachenie znachenie;
        Uzel* levyy = nullptr; Uzel* pravyy = nullptr;
        Uzel(const Klyuch& k, Znachenie z) : klyuch(k), znachenie(z) {}
    };
    Uzel* koren_ = nullptr;
    size_t razmer_ = 0;

public:
    ~DerevoPoiska() override { unichtozhit_iterativno(); }

    RezultatVstavki vstavka(const Klyuch& k, Znachenie z) override {
        Uzel** tekushchiy = &koren_;
        while (*tekushchiy) {
            if      (klyuch_menshe(k, (*tekushchiy)->klyuch)) tekushchiy = &(*tekushchiy)->levyy;
            else if (klyuch_menshe((*tekushchiy)->klyuch, k)) tekushchiy = &(*tekushchiy)->pravyy;
            else { (*tekushchiy)->znachenie = z; return RezultatVstavki::Obnovlen; }
        }
        *tekushchiy = new Uzel(k, z);
        ++razmer_;
        return RezultatVstavki::Novyy;
    }

    bool poisk(const Klyuch& k, Znachenie& vyhod) const override {
        Uzel* tekushchiy = koren_;
        while (tekushchiy) {
            if      (klyuch_menshe(k, tekushchiy->klyuch)) tekushchiy = tekushchiy->levyy;
            else if (klyuch_menshe(tekushchiy->klyuch, k)) tekushchiy = tekushchiy->pravyy;
            else { vyhod = tekushchiy->znachenie; return true; }
        }
        return false;
    }

    RezultatUdaleniya udalenie(const Klyuch& k) override {
        Uzel** roditel_ssylka = &koren_;
        Uzel* tekushchiy = koren_;
        while (tekushchiy) {
            if      (klyuch_menshe(k, tekushchiy->klyuch)) { roditel_ssylka = &tekushchiy->levyy; tekushchiy = tekushchiy->levyy; }
            else if (klyuch_menshe(tekushchiy->klyuch, k)) { roditel_ssylka = &tekushchiy->pravyy; tekushchiy = tekushchiy->pravyy; }
            else break;
        }
        if (!tekushchiy) return RezultatUdaleniya::Otsutstvoval;

        if (!tekushchiy->levyy) {
            *roditel_ssylka = tekushchiy->pravyy; delete tekushchiy;
        } else if (!tekushchiy->pravyy) {
            *roditel_ssylka = tekushchiy->levyy; delete tekushchiy;
        } else {
            Uzel** ssylka_na_preemnika = &tekushchiy->pravyy;
            Uzel* preemnik = tekushchiy->pravyy;
            while (preemnik->levyy) { ssylka_na_preemnika = &preemnik->levyy; preemnik = preemnik->levyy; }
            tekushchiy->klyuch = move(preemnik->klyuch);
            tekushchiy->znachenie = preemnik->znachenie;
            *ssylka_na_preemnika = preemnik->pravyy;
            delete preemnik;
        }
        --razmer_;
        return RezultatUdaleniya::Udalen;
    }

    size_t razmer() const override { return razmer_; }

    void obhod_po_poryadku(const function<bool(const Klyuch&, Znachenie)>& obrabotchik) const override {
        vector<Uzel*> stek;
        Uzel* tekushchiy = koren_;
        while (tekushchiy || !stek.empty()) {
            while (tekushchiy) { stek.push_back(tekushchiy); tekushchiy = tekushchiy->levyy; }
            tekushchiy = stek.back(); stek.pop_back();
            if (!obrabotchik(tekushchiy->klyuch, tekushchiy->znachenie)) return;
            tekushchiy = tekushchiy->pravyy;
        }
    }

private:
    void unichtozhit_iterativno() {
        if (!koren_) return;
        vector<Uzel*> stek;
        stek.push_back(koren_);
        while (!stek.empty()) {
            Uzel* u = stek.back(); stek.pop_back();
            if (u->levyy) stek.push_back(u->levyy);
            if (u->pravyy) stek.push_back(u->pravyy);
            delete u;
        }
        koren_ = nullptr; razmer_ = 0;
    }
};


// КЧ-дерево

class KrasnoChernoeDerevo : public ISlovar {
    enum Tsvet : uint8_t { Krasnyy, Chernyy };
    struct Uzel {
        Klyuch klyuch; Znachenie znachenie;
        Uzel* levyy; Uzel* pravyy; Uzel* roditel;
        Tsvet tsvet;
        Uzel() : levyy(this), pravyy(this), roditel(this), tsvet(Chernyy) {}
        Uzel(const Klyuch& k, Znachenie z, Uzel* nil)
            : klyuch(k), znachenie(z), levyy(nil), pravyy(nil), roditel(nil), tsvet(Krasnyy) {}
    };

    Uzel  nil_;
    Uzel* koren_;
    size_t razmer_ = 0;

public:
    KrasnoChernoeDerevo() : koren_(&nil_) {}
    ~KrasnoChernoeDerevo() override { unichtozhit_iterativno(); }

    RezultatVstavki vstavka(const Klyuch& k, Znachenie z) override {
        Uzel* roditel = &nil_;
        Uzel* tekushchiy = koren_;
        while (tekushchiy != &nil_) {
            roditel = tekushchiy;
            if      (klyuch_menshe(k, tekushchiy->klyuch)) tekushchiy = tekushchiy->levyy;
            else if (klyuch_menshe(tekushchiy->klyuch, k)) tekushchiy = tekushchiy->pravyy;
            else { tekushchiy->znachenie = z; return RezultatVstavki::Obnovlen; }
        }
        Uzel* novyy = new Uzel(k, z, &nil_);
        novyy->roditel = roditel;
        if (roditel == &nil_)                       koren_ = novyy;
        else if (klyuch_menshe(k, roditel->klyuch)) roditel->levyy = novyy;
        else                                        roditel->pravyy = novyy;
        ispravit_posle_vstavki(novyy);
        ++razmer_;
        return RezultatVstavki::Novyy;
    }

    bool poisk(const Klyuch& k, Znachenie& vyhod) const override {
        Uzel* tekushchiy = koren_;
        while (tekushchiy != &nil_) {
            if      (klyuch_menshe(k, tekushchiy->klyuch)) tekushchiy = tekushchiy->levyy;
            else if (klyuch_menshe(tekushchiy->klyuch, k)) tekushchiy = tekushchiy->pravyy;
            else { vyhod = tekushchiy->znachenie; return true; }
        }
        return false;
    }

    RezultatUdaleniya udalenie(const Klyuch& k) override {
        Uzel* udalyaemyy = koren_;
        while (udalyaemyy != &nil_) {
            if      (klyuch_menshe(k, udalyaemyy->klyuch)) udalyaemyy = udalyaemyy->levyy;
            else if (klyuch_menshe(udalyaemyy->klyuch, k)) udalyaemyy = udalyaemyy->pravyy;
            else break;
        }
        if (udalyaemyy == &nil_) return RezultatUdaleniya::Otsutstvoval;

        Uzel* peremeshchaemyy = udalyaemyy;
        Tsvet iskhodnyy_tsvet = peremeshchaemyy->tsvet;
        Uzel* zamestitel;
        if (udalyaemyy->levyy == &nil_) {
            zamestitel = udalyaemyy->pravyy;
            perevesit(udalyaemyy, udalyaemyy->pravyy);
        } else if (udalyaemyy->pravyy == &nil_) {
            zamestitel = udalyaemyy->levyy;
            perevesit(udalyaemyy, udalyaemyy->levyy);
        } else {
            peremeshchaemyy = minimum(udalyaemyy->pravyy);
            iskhodnyy_tsvet = peremeshchaemyy->tsvet;
            zamestitel = peremeshchaemyy->pravyy;
            if (peremeshchaemyy->roditel == udalyaemyy) {
                zamestitel->roditel = peremeshchaemyy;
            } else {
                perevesit(peremeshchaemyy, peremeshchaemyy->pravyy);
                peremeshchaemyy->pravyy = udalyaemyy->pravyy;
                peremeshchaemyy->pravyy->roditel = peremeshchaemyy;
            }
            perevesit(udalyaemyy, peremeshchaemyy);
            peremeshchaemyy->levyy = udalyaemyy->levyy;
            peremeshchaemyy->levyy->roditel = peremeshchaemyy;
            peremeshchaemyy->tsvet = udalyaemyy->tsvet;
        }
        delete udalyaemyy;
        --razmer_;
        if (iskhodnyy_tsvet == Chernyy) ispravit_posle_udaleniya(zamestitel);
        return RezultatUdaleniya::Udalen;
    }

    size_t razmer() const override { return razmer_; }

    void obhod_po_poryadku(const function<bool(const Klyuch&, Znachenie)>& obrabotchik) const override {
        vector<Uzel*> stek;
        Uzel* tekushchiy = koren_;
        while (tekushchiy != &nil_ || !stek.empty()) {
            while (tekushchiy != &nil_) { stek.push_back(tekushchiy); tekushchiy = tekushchiy->levyy; }
            tekushchiy = stek.back(); stek.pop_back();
            if (!obrabotchik(tekushchiy->klyuch, tekushchiy->znachenie)) return;
            tekushchiy = tekushchiy->pravyy;
        }
    }

private:
    void povorot_vlevo(Uzel* x) {
        Uzel* y = x->pravyy;
        x->pravyy = y->levyy;
        if (y->levyy != &nil_) y->levyy->roditel = x;
        y->roditel = x->roditel;
        if (x->roditel == &nil_)         koren_ = y;
        else if (x == x->roditel->levyy) x->roditel->levyy = y;
        else                             x->roditel->pravyy = y;
        y->levyy = x; x->roditel = y;
    }
    void povorot_vpravo(Uzel* x) {
        Uzel* y = x->levyy;
        x->levyy = y->pravyy;
        if (y->pravyy != &nil_) y->pravyy->roditel = x;
        y->roditel = x->roditel;
        if (x->roditel == &nil_)         koren_ = y;
        else if (x == x->roditel->pravyy) x->roditel->pravyy = y;
        else                              x->roditel->levyy = y;
        y->pravyy = x; x->roditel = y;
    }

    void ispravit_posle_vstavki(Uzel* z) {
        while (z->roditel->tsvet == Krasnyy) {
            if (z->roditel == z->roditel->roditel->levyy) {
                Uzel* dyadya = z->roditel->roditel->pravyy;
                if (dyadya->tsvet == Krasnyy) {
                    z->roditel->tsvet = Chernyy; dyadya->tsvet = Chernyy;
                    z->roditel->roditel->tsvet = Krasnyy; z = z->roditel->roditel;
                } else {
                    if (z == z->roditel->pravyy) { z = z->roditel; povorot_vlevo(z); }
                    z->roditel->tsvet = Chernyy; z->roditel->roditel->tsvet = Krasnyy;
                    povorot_vpravo(z->roditel->roditel);
                }
            } else {
                Uzel* dyadya = z->roditel->roditel->levyy;
                if (dyadya->tsvet == Krasnyy) {
                    z->roditel->tsvet = Chernyy; dyadya->tsvet = Chernyy;
                    z->roditel->roditel->tsvet = Krasnyy; z = z->roditel->roditel;
                } else {
                    if (z == z->roditel->levyy) { z = z->roditel; povorot_vpravo(z); }
                    z->roditel->tsvet = Chernyy; z->roditel->roditel->tsvet = Krasnyy;
                    povorot_vlevo(z->roditel->roditel);
                }
            }
        }
        koren_->tsvet = Chernyy;
    }

    void perevesit(Uzel* u, Uzel* v) {
        if (u->roditel == &nil_)          koren_ = v;
        else if (u == u->roditel->levyy)  u->roditel->levyy = v;
        else                              u->roditel->pravyy = v;
        v->roditel = u->roditel;
    }
    Uzel* minimum(Uzel* x) const { while (x->levyy != &nil_) x = x->levyy; return x; }

    void ispravit_posle_udaleniya(Uzel* x) {
        while (x != koren_ && x->tsvet == Chernyy) {
            if (x == x->roditel->levyy) {
                Uzel* brat = x->roditel->pravyy;
                if (brat->tsvet == Krasnyy) { brat->tsvet = Chernyy; x->roditel->tsvet = Krasnyy; povorot_vlevo(x->roditel); brat = x->roditel->pravyy; }
                if (brat->levyy->tsvet == Chernyy && brat->pravyy->tsvet == Chernyy) {
                    brat->tsvet = Krasnyy; x = x->roditel;
                } else {
                    if (brat->pravyy->tsvet == Chernyy) { brat->levyy->tsvet = Chernyy; brat->tsvet = Krasnyy; povorot_vpravo(brat); brat = x->roditel->pravyy; }
                    brat->tsvet = x->roditel->tsvet; x->roditel->tsvet = Chernyy; brat->pravyy->tsvet = Chernyy;
                    povorot_vlevo(x->roditel); x = koren_;
                }
            } else {
                Uzel* brat = x->roditel->levyy;
                if (brat->tsvet == Krasnyy) { brat->tsvet = Chernyy; x->roditel->tsvet = Krasnyy; povorot_vpravo(x->roditel); brat = x->roditel->levyy; }
                if (brat->pravyy->tsvet == Chernyy && brat->levyy->tsvet == Chernyy) {
                    brat->tsvet = Krasnyy; x = x->roditel;
                } else {
                    if (brat->levyy->tsvet == Chernyy) { brat->pravyy->tsvet = Chernyy; brat->tsvet = Krasnyy; povorot_vlevo(brat); brat = x->roditel->levyy; }
                    brat->tsvet = x->roditel->tsvet; x->roditel->tsvet = Chernyy; brat->levyy->tsvet = Chernyy;
                    povorot_vpravo(x->roditel); x = koren_;
                }
            }
        }
        x->tsvet = Chernyy;
    }

    void unichtozhit_iterativno() {
        if (koren_ == &nil_) return;
        vector<Uzel*> stek;
        stek.push_back(koren_);
        while (!stek.empty()) {
            Uzel* u = stek.back(); stek.pop_back();
            if (u->levyy != &nil_) stek.push_back(u->levyy);
            if (u->pravyy != &nil_) stek.push_back(u->pravyy);
            delete u;
        }
        koren_ = &nil_; razmer_ = 0;
    }
};


// драйвер (io-format.md)

static bool eto_probelnyy(unsigned char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\v' || c == '\f';
}

static bool klyuch_korrektnyy(string_view s) {
    if (s.size() < 1 || s.size() > 256) return false;
    for (unsigned char c : s) if (c <= 0x20 || c == 0x7F) return false;
    return true;
}

static bool razobrat_znachenie(string_view s, Znachenie& vyhod) {
    if (s.empty()) return false;
    size_t i = 0;
    if (s[0] == '-') { i = 1; if (i == s.size()) return false; }
    for (size_t j = i; j < s.size(); ++j)
        if (s[j] < '0' || s[j] > '9') return false;
    Znachenie z{};
    auto [ptr, ec] = from_chars(s.data(), s.data() + s.size(), z, 10);
    if (ec != errc{} || ptr != s.data() + s.size()) return false;
    vyhod = z;
    return true;
}

static vector<string_view> razbit_na_tokeny(string_view stroka) {
    vector<string_view> tokeny;
    size_t i = 0, n = stroka.size();
    while (i < n) {
        while (i < n && eto_probelnyy((unsigned char)stroka[i])) ++i;
        size_t j = i;
        while (j < n && !eto_probelnyy((unsigned char)stroka[j])) ++j;
        if (j > i) tokeny.push_back(stroka.substr(i, j - i));
        i = j;
    }
    return tokeny;
}

static int zapustit(ISlovar* slovar, const string& put_vhoda, const string& put_vyhoda,
                    const string& realizatsiya, const string& heshestvo) {
    // 1. Читаем входной файл
    ifstream vhod(put_vhoda, ios::binary);
    if (!vhod) return 1;
    string vse((istreambuf_iterator<char>(vhod)), istreambuf_iterator<char>());

    ofstream vyhod(put_vyhoda, ios::binary);
    if (!vyhod) return 1;

    size_t komand_vypolneno = 0;

    // 2. Засекаем время перед началом обработки команд
    auto start_time = Clock::now();

    size_t pozitsiya = 0, n = vse.size();
    while (pozitsiya <= n) {
        size_t perevod = vse.find('\n', pozitsiya);
        if (perevod == string::npos) perevod = n;
        string_view stroka(vse.data() + pozitsiya, perevod - pozitsiya);
        pozitsiya = perevod + 1;

        auto tokeny = razbit_na_tokeny(stroka);
        if (tokeny.empty()) { if (perevod == n) break; continue; }

        string_view komanda = tokeny[0];
        Znachenie z{};
        if (komanda == "INSERT" && tokeny.size() == 3 && klyuch_korrektnyy(tokeny[1]) && razobrat_znachenie(tokeny[2], z)) {
            auto r = slovar->vstavka(string(tokeny[1]), z);
            vyhod << (r == RezultatVstavki::Novyy ? "NEW" : "UPDATED") << '\n';
            ++komand_vypolneno;
        } else if (komanda == "FIND" && tokeny.size() == 2 && klyuch_korrektnyy(tokeny[1])) {
            if (slovar->poisk(string(tokeny[1]), z)) vyhod << z << '\n';
            else                                     vyhod << "NOT_FOUND\n";
            ++komand_vypolneno;
        } else if (komanda == "ERASE" && tokeny.size() == 2 && klyuch_korrektnyy(tokeny[1])) {
            auto r = slovar->udalenie(string(tokeny[1]));
            vyhod << (r == RezultatUdaleniya::Udalen ? "ERASED" : "ABSENT") << '\n';
            ++komand_vypolneno;
        } else if (komanda == "SIZE" && tokeny.size() == 1) {
            vyhod << slovar->razmer() << '\n';
            ++komand_vypolneno;
        } else if (komanda == "DUMP" && tokeny.size() == 1) {
            vector<pair<Klyuch, Znachenie>> vse_pary;
            slovar->obhod_po_poryadku([&](const Klyuch& k, Znachenie zz){ vse_pary.emplace_back(k, zz); return true; });
            vyhod << "DUMP " << vse_pary.size() << '\n';
            for (auto& [k, zz] : vse_pary) vyhod << k << ' ' << zz << '\n';
            ++komand_vypolneno;
        } else {
            vyhod << "BAD\n";
        }
        if (perevod == n) break;
    }

    // 3. Останавливаем таймер и считаем разницу в миллисекундах
    auto end_time = Clock::now();
    double ms = chrono::duration<double, milli>(end_time - start_time).count();

    // 4. Выводим понятный результат в консоль
    cerr << "----------------------------------------\n"
         << "Реализация: " << realizatsiya << (realizatsiya == "hash" ? " (" + heshestvo + ")" : "") << "\n"
         << "Выполнено команд: " << komand_vypolneno << "\n"
         << "Время работы: " << ms << " мс\n"
         << "----------------------------------------\n";

    return 0;
}


// генератор коллизий (n-way, не 2-way)

static vector<string> gen_collision_keys(long long N, uint64_t seed) {
    mt19937_64 rng(seed);
    // 1. Ищем пару коротких строк a, b одинаковой длины с h31(a) == h31(b).
    const int SAMPLES = 500'000;
    vector<string> pool;
    pool.reserve(SAMPLES);
    for (int i = 0; i < SAMPLES; ++i) {
        string s(8, 'a');
        for (char& c : s) c = char('a' + (rng() % 26));
        pool.push_back(move(s));
    }
    vector<pair<uint32_t, size_t>> hs;
    hs.reserve(SAMPLES);
    for (size_t i = 0; i < pool.size(); ++i) {
        hs.emplace_back((uint32_t)hesh31(pool[i]), i);
    }
    sort(hs.begin(), hs.end());
    string a, b;
    bool found = false;
    for (size_t i = 1; i < hs.size() && !found; ++i) {
        if (hs[i].first == hs[i-1].first) {
            a = pool[hs[i-1].second];
            b = pool[hs[i].second];
            if (a != b) found = true;
        }
    }
    if (!found) { fprintf(stderr, "gen: no birthday collision\n"); exit(1); }
    fprintf(stderr, "gen: core %s / %s  h=%08x\n",
            a.c_str(), b.c_str(), (uint32_t)hesh31(a));

    // 2. Строим N ключей как все 2^k комбинаций блоков a и b.
    int k = 0;
    while ((1LL << k) < N) ++k;
    long long total = (1LL << k);
    if (total > (long long)N) total = N;
    vector<string> keys;
    keys.reserve((size_t)total);
    for (long long mask = 0; mask < total; ++mask) {
        string key;
        key.reserve((size_t)k * 8);
        for (int bit = 0; bit < k; ++bit) {
            key += ((mask >> bit) & 1) ? b : a;
        }
        keys.push_back(move(key));
    }
    return keys;
}


// замеры (3x3) + пункт А (hash_rand)

using Clock = chrono::steady_clock;

static double quantile(vector<double> v, double q) {
    if (v.empty()) return 0;
    sort(v.begin(), v.end());
    double pos = q * (v.size() - 1);
    size_t lo = (size_t)pos, hi = min(lo + 1, v.size() - 1);
    double frac = pos - lo;
    return v[lo] * (1 - frac) + v[hi] * frac;
}

// Уникальные ключи: генерируем 2N с запасом, sort+unique, перемешиваем.
static vector<string> gen_random_keys(long long N, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<string> pool;
    pool.reserve((size_t)N * 2);
    for (long long i = 0; i < N * 2; ++i) {
        int len = 8 + (int)(rng() % 9);
        string s(len, 'a');
        for (char& c : s) c = char('a' + (rng() % 26));
        pool.push_back(move(s));
    }
    sort(pool.begin(), pool.end(), [](const string& a, const string& b){ return klyuch_menshe(a, b); });
    pool.erase(unique(pool.begin(), pool.end()), pool.end());
    if ((long long)pool.size() < N) {
        fprintf(stderr, "gen_random: not enough unique keys (%zu < %lld)\n",
                pool.size(), N);
        exit(1);
    }
    shuffle(pool.begin(), pool.end(), rng);
    pool.resize((size_t)N);
    return pool;
}

static vector<string> gen_sorted_keys(long long N, uint64_t seed) {
    auto k = gen_random_keys(N, seed);
    sort(k.begin(), k.end(), [](const string& a, const string& b){ return klyuch_menshe(a, b); });
    return k;
}

static void measure_impl(const vector<string>& keys,
                         const char* load, long long N, const char* impl,
                         int reps, bool do_warmup = true) {
    auto make = [&]() -> unique_ptr<ISlovar> {
        if (strcmp(impl, "hash") == 0) return make_unique<HashTablica>(HeshFunktsiya(hesh31));
        if (strcmp(impl, "bst")  == 0) return make_unique<DerevoPoiska>();
        return make_unique<KrasnoChernoeDerevo>();
    };

    if (do_warmup) {
        auto dd = make();
        auto w_deadline = Clock::now() + chrono::seconds(5);
        for (auto& k : keys) {
            dd->vstavka(k, (Znachenie)k.size());
            if (Clock::now() > w_deadline) break;
        }
    }

    vector<double> t;
    t.reserve(reps);
    bool timeout = false;
    for (int r = 0; r < reps; ++r) {
        auto dd = make();
        auto t0 = Clock::now();
        auto deadline = t0 + chrono::seconds(10);
        Znachenie z; volatile Znachenie sink = 0;
        bool this_timeout = false;
        size_t cnt = 0;
        for (auto& k : keys) {
            dd->vstavka(k, (Znachenie)k.size());
            if ((++cnt & 0xFF) == 0 && Clock::now() > deadline) { this_timeout = true; break; }
        }
        if (!this_timeout) {
            for (auto& k : keys) {
                if (dd->poisk(k, z)) sink = sink ^ z;
                if ((++cnt & 0xFF) == 0 && Clock::now() > deadline) { this_timeout = true; break; }
            }
        }
        (void)sink;
        if (this_timeout) { timeout = true; break; }
        auto t1 = Clock::now();
        t.push_back(chrono::duration<double>(t1 - t0).count());
    }

    if (timeout || t.empty()) {
        printf("%s,%lld,%s,-1,-1\n", load, N, impl);
    } else {
        printf("%s,%lld,%s,%.9f,%.9f\n", load, N, impl,
               quantile(t, 0.5), quantile(t, 0.75) - quantile(t, 0.25));
    }
    fflush(stdout);
}

static int run_bench() {
    const vector<long long> sizes = {1000, 3000, 10000, 30000, 100000};
    const int reps = 7;
    const uint64_t seed = 43342;
    printf("load,n,impl,t_med,t_iqr\n");
    for (long long N : sizes) {
        auto rnd = gen_random_keys(N, seed);
        auto srt = gen_sorted_keys(N, seed);
        auto col = gen_collision_keys(N, seed);
        struct Case { const char* name; vector<string>* keys; };
        Case cases[] = { {"random", &rnd}, {"sorted", &srt}, {"collisions", &col} };
        int reps_local = (N >= 30000) ? 1 : reps;
        for (auto& c : cases) {
            measure_impl(*c.keys, c.name, N, "hash", reps_local);
            measure_impl(*c.keys, c.name, N, "bst",  reps_local);
            measure_impl(*c.keys, c.name, N, "tree", reps_local);
        }
    }
    return 0;
}
//под пункт А!
static int run_bench_hash_rand() {
    const vector<long long> sizes = {1000, 3000, 10000, 30000, 100000};
    const int reps = 7;
    const uint64_t seed = 43342;//Меняем сид чтобы ключи были такимиже как в gen_sollutions
    const uint64_t base1 = 1234567890123456789ull % MOD61;
    const uint64_t base2 = 9876543210987654321ull % MOD61;
    fprintf(stderr, "base1 = %llu, base2 = %llu\n",
            (unsigned long long)base1, (unsigned long long)base2);

    struct Spec { const char* name; HeshFunktsiya fn; };
    vector<Spec> specs = {
        {"h31",            HeshFunktsiya(hesh31)},
        {"h31seed:1",      [](string_view s){ return hesh31_s_seed(s, 1u); }},
        {"h31seed:777",    [](string_view s){ return hesh31_s_seed(s, 777u); }},
        {"randpoly:base1", RandPolyHash(base1)},
        {"randpoly:base2", RandPolyHash(base2)},
    };
//Здесь мы генерируем худший случай со временем в bench_rand_hash
    printf("load,n,hash_spec,t_med,t_iqr\n");
    for (long long N : sizes) {
        auto col = gen_collision_keys(N, seed);//Здесь генерируется худший случай для h31
        auto rnd = gen_random_keys(N, seed);
        int reps_local = (N >= 30000) ? 1 : reps;
        for (auto& sp : specs) {
            auto measure_hf = [&](const vector<string>& keys, const char* load){
                HeshFunktsiya hf = sp.fn;
                {
                    HashTablica ht(hf);
                    auto w_deadline = Clock::now() + chrono::seconds(5);
                    for (auto& k : keys) {
                        ht.vstavka(k, (Znachenie)k.size());
                        if (Clock::now() > w_deadline) break;
                    }
                }
                vector<double> t; t.reserve(reps_local);
                bool timeout = false;
                for (int r = 0; r < reps_local; ++r) {
                    HashTablica ht(hf);
                    auto t0 = Clock::now();
                    auto deadline = t0 + chrono::seconds(10);
                    Znachenie z; volatile Znachenie sink = 0;
                    bool this_timeout = false;
                    size_t cnt = 0;
                    for (auto& k : keys) {
                        ht.vstavka(k, (Znachenie)k.size());
                        if ((++cnt & 0xFF) == 0 && Clock::now() > deadline) { this_timeout = true; break; }
                    }
                    if (!this_timeout) {
                        for (auto& k : keys) {
                            if (ht.poisk(k, z)) sink = sink ^ z;
                            if ((++cnt & 0xFF) == 0 && Clock::now() > deadline) { this_timeout = true; break; }
                        }
                    }
                    (void)sink;
                    if (this_timeout) { timeout = true; break; }
                    auto t1 = Clock::now();
                    t.push_back(chrono::duration<double>(t1 - t0).count());
                }
                if (timeout || t.empty())
                    printf("%s,%lld,%s,-1,-1\n", load, N, sp.name);
                else
                    printf("%s,%lld,%s,%.9f,%.9f\n", load, N, sp.name,
                           quantile(t, 0.5), quantile(t, 0.75) - quantile(t, 0.25));
                fflush(stdout);
            };
            measure_hf(col, "collisions");
            measure_hf(rnd, "random");
        }
    }
    return 0;
}


// тесты

static int test_random_vs_stdmap() {
    mt19937_64 rng(43342);
    const int OPS = 100'000;
    HashTablica hash{HeshFunktsiya(hesh31)};
    DerevoPoiska bst;
    KrasnoChernoeDerevo tree;
    map<string, Znachenie> ref;

    for (int i = 0; i < OPS; ++i) {
        int op = rng() % 3;
        int len = 1 + (rng() % 8);
        string k(len, 'a');
        for (char& c : k) c = char('a' + (rng() % 26));
        Znachenie z = (Znachenie)(rng() % 1000);
        if (op == 0) {
            bool rn = !ref.count(k);
            auto rh = hash.vstavka(k, z);
            auto rb = bst.vstavka(k, z);
            auto rt = tree.vstavka(k, z);
            bool ok = (rh == (rn ? RezultatVstavki::Novyy : RezultatVstavki::Obnovlen)) &&
                      (rb == (rn ? RezultatVstavki::Novyy : RezultatVstavki::Obnovlen)) &&
                      (rt == (rn ? RezultatVstavki::Novyy : RezultatVstavki::Obnovlen));
            if (!ok) { fprintf(stderr, "insert mismatch at %d\n", i); return 1; }
            ref[k] = z;
        } else if (op == 1) {
            Znachenie vh = -1, vb = -1, vt = -1;
            bool fh = hash.poisk(k, vh);
            bool fb = bst.poisk(k, vb);
            bool ft = tree.poisk(k, vt);
            bool rh = ref.count(k) > 0;
            if (fh != rh || fb != rh || ft != rh) { fprintf(stderr, "find mismatch at %d\n", i); return 1; }
            if (rh && (vh != ref[k] || vb != ref[k] || vt != ref[k])) { fprintf(stderr, "find value mismatch at %d\n", i); return 1; }
        } else {
            bool rh = ref.count(k) > 0;
            auto eh = hash.udalenie(k);
            auto eb = bst.udalenie(k);
            auto et = tree.udalenie(k);
            bool ok = (eh == (rh ? RezultatUdaleniya::Udalen : RezultatUdaleniya::Otsutstvoval)) &&
                      (eb == (rh ? RezultatUdaleniya::Udalen : RezultatUdaleniya::Otsutstvoval)) &&
                      (et == (rh ? RezultatUdaleniya::Udalen : RezultatUdaleniya::Otsutstvoval));
            if (!ok) { fprintf(stderr, "erase mismatch at %d\n", i); return 1; }
            if (rh) ref.erase(k);
        }
        if ((int)hash.razmer() != (int)ref.size() ||
            (int)bst.razmer()  != (int)ref.size() ||
            (int)tree.razmer() != (int)ref.size()) {
            fprintf(stderr, "size mismatch at %d\n", i); return 1;
        }
    }
    printf("OK: random_vs_stdmap, %d ops, size=%zu\n", OPS, ref.size());
    return 0;
}

static int test_hash_tombs() {
    {
        HashTablica h{HeshFunktsiya(hesh31)};
        const int N = 50000;
        for (int i = 0; i < N; ++i) {
            h.vstavka("key" + to_string(i), i);
        }
        if (h.razmer() != (size_t)N) {
            fprintf(stderr, "size after insert: %zu != %d\n", h.razmer(), N); return 1;
        }
        for (int i = 0; i < N; i += 2) {
            if (h.udalenie("key" + to_string(i)) != RezultatUdaleniya::Udalen) {
                fprintf(stderr, "erase %d\n", i); return 1;
            }
        }
        if (h.razmer() != (size_t)(N / 2)) {
            fprintf(stderr, "size after erase: %zu != %d\n", h.razmer(), N / 2); return 1;
        }
        Znachenie z;
        for (int i = 0; i < N; ++i) {
            bool found = h.poisk("key" + to_string(i), z);
            if ((i % 2 == 0) && found) {
                fprintf(stderr, "erased %d still found\n", i); return 1;
            }
            if ((i % 2 == 1) && (!found || z != i)) {
                fprintf(stderr, "kept %d not found\n", i); return 1;
            }
        }
    }
    {
        HashTablica h{HeshFunktsiya(hesh31)};
        const int CYCLES = 20000;
        for (int i = 0; i < CYCLES; ++i) {
            h.vstavka("tomb" + to_string(i), i);
            h.udalenie("tomb" + to_string(i));
        }
        if (h.razmer() != 0) {
            fprintf(stderr, "tomb size %zu != 0\n", h.razmer()); return 1;
        }
        for (int i = 0; i < 100; ++i) {
            h.vstavka("new" + to_string(i), i);
        }
        for (int i = 0; i < 100; ++i) {
            Znachenie z;
            if (!h.poisk("new" + to_string(i), z) || z != i) {
                fprintf(stderr, "new %d after tombs\n", i); return 1;
            }
        }
    }
    printf("OK: hash_tombs\n");
    return 0;
}

static int test_bst_deep() {
    DerevoPoiska t;
    const int N = 100'000;
    for (int i = 0; i < N; ++i) {
        char buf[32]; snprintf(buf, sizeof(buf), "%06d", i);
        t.vstavka(buf, i);
    }
    if (t.razmer() != (size_t)N) { fprintf(stderr, "size\n"); return 1; }
    Znachenie z;
    for (int i = 0; i < N; i += 97) {
        char buf[32]; snprintf(buf, sizeof(buf), "%06d", i);
        if (!t.poisk(buf, z) || z != i) { fprintf(stderr, "find %d\n", i); return 1; }
    }
    for (int i = 0; i < N; i += 1000) {
        char buf[32]; snprintf(buf, sizeof(buf), "%06d", i);
        if (t.udalenie(buf) != RezultatUdaleniya::Udalen) {
            fprintf(stderr, "erase %d\n", i); return 1;
        }
    }
    printf("OK: bst_deep, %d sorted keys\n", N);
    return 0;
}


int main(int argc, char** argv) {
    try {
        if (argc < 2) {
            cerr << "usage:\n"
                 << "  solution --impl hash|bst|tree [--hash SPEC] IN OUT\n"
                 << "  solution gen_collisions N [seed]\n"
                 << "  solution bench\n"
                 << "  solution bench_hash_rand\n"
                 << "  solution test_random_vs_stdmap\n"
                 << "  solution test_hash_tombs\n"
                 << "  solution test_bst_deep\n";
            return 2;
        }
        string rezhim = argv[1];

        if (rezhim == "gen_collisions") {
            if (argc < 3) { cerr << "usage: gen_collisions N [seed]\n"; return 2; }
            long long N = atoll(argv[2]);
            uint64_t seed = (argc >= 4) ? strtoull(argv[3], nullptr, 10) : 43342ull;
            if (N <= 0) { cerr << "N must be positive\n"; return 2; }
            auto keys = gen_collision_keys(N, seed);
            for (auto& k : keys) printf("%s\n", k.c_str());
            return 0;
        }
        if (rezhim == "bench")                   return run_bench();
        if (rezhim == "bench_hash_rand")         return run_bench_hash_rand();
        if (rezhim == "test_random_vs_stdmap")   return test_random_vs_stdmap();
        if (rezhim == "test_hash_tombs")         return test_hash_tombs();
        if (rezhim == "test_bst_deep")           return test_bst_deep();

        string realizatsiya;
        string heshestvo = "h31";
        vector<string> puti;
        for (int i = 1; i < argc; ++i) {
            string a = argv[i];
            if (a == "--impl" && i + 1 < argc) realizatsiya = argv[++i];
            else if (a == "--hash" && i + 1 < argc) heshestvo = argv[++i];
            else if (!a.empty() && a[0] == '-') {
                cerr << "unknown arg: " << a << "\n";
                return 2;
            }
            else puti.push_back(move(a));
        }
        if ((realizatsiya != "hash" && realizatsiya != "bst" && realizatsiya != "tree") || puti.size() != 2) {
            cerr << "usage: solution --impl hash|bst|tree [--hash SPEC] IN OUT\n";
            return 2;
        }
        if (realizatsiya != "hash" && heshestvo != "h31") {
            cerr << "warning: --hash ignored for impl != hash\n";
        }

        unique_ptr<ISlovar> slovar;
        if (realizatsiya == "hash") {
            HeshFunktsiya hf;
            if (heshestvo == "h31") {
                hf = HeshFunktsiya(hesh31);
            } else if (heshestvo.rfind("h31seed:", 0) == 0) {
                uint32_t seed = (uint32_t)strtoul(heshestvo.c_str() + 8, nullptr, 10);
                hf = [seed](string_view s){ return hesh31_s_seed(s, seed); };
            } else if (heshestvo.rfind("randpoly:", 0) == 0) {
                uint64_t base = strtoull(heshestvo.c_str() + 9, nullptr, 10);
                if (base == 0) base = random_base();
                cerr << "randpoly base = " << base << "\n";
                hf = RandPolyHash(base);
            } else {
                cerr << "unknown --hash spec: " << heshestvo << "\n"; return 2;
            }
            slovar = make_unique<HashTablica>(move(hf));
        } else if (realizatsiya == "bst") {
            slovar = make_unique<DerevoPoiska>();
        } else {
            slovar = make_unique<KrasnoChernoeDerevo>();
        }
        return zapustit(slovar.get(), puti[0], puti[1], realizatsiya, heshestvo);
    } catch (const bad_alloc&) {
        cerr << "out of memory\n"; return 1;
    } catch (const exception& e) {
        cerr << "unexpected: " << e.what() << "\n"; return 1;
    } catch (...) {
        cerr << "unexpected\n"; return 1;
    }
}