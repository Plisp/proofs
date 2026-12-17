{-# OPTIONS --exact-split --rewriting #-}

open import Agda.Primitive
open import logic
open import path
open import function
open import types
open import list
open import bool
open import functor
open import arith
open import op


{-
  lss 2026 stuff
-}
nand : (A B : Set) → Set
nand A B =  ¬ A ＋ ¬ B

-- constructively weaker
nand-nand2 : ∀{A B} → nand A B → ¬ (A × B)
nand-nand2 (inl na) ab = na (fst ab)
nand-nand2 (inr nb) ab = nb (snd ab)

nand-rec : {A B C : Set} → (¬ A → C) → (¬ B → C) → nand A B → C
nand-rec nac nbc (inl na) = nac na
nand-rec nac nbc (inr nb) = nbc nb

nand-left : ∀{A B} → A → nand A B → (¬ B)
nand-left a (inl na) = λ _ → na a
nand-left a (inr nb) = nb

-- oot/two is bool
bool-perm-fix : (f : Bool → Bool) → (b : Bool) → f (f (f b)) ＝ f b
bool-perm-fix f b with decide-bool (f true) | decide-bool (f false)
bool-perm-fix f true | inl p | _ =  ap f (ap f p ∙ p)
bool-perm-fix f false | inl p | inr q = ap f (ap f q ∙ q)
bool-perm-fix f false | inr p | inr q = ap f (ap f q ∙ q)
bool-perm-fix f false | inl p | inl x = ap (f ∘ f) x ∙ ap f p ∙ p ∙ (sym＝ x)
bool-perm-fix f false | inr p | inl x = ap (f ∘ f) x ∙ ap f p ∙ x ∙ sym＝ x
bool-perm-fix f true | inr p | inl x = ap (f ∘ f) p ∙ ap f x ∙ p ∙ sym＝ p
bool-perm-fix f true | inr p | inr x = ap (f ∘ f) p ∙ ap f x ∙ x ∙ sym＝ p

-- ineq
fact : ℕ → ℕ
fact 0 = 1
fact (suc n) = (suc n) * fact n

fact-mult : ∀ n m → fact n * fact m ≤ fact (n + m)
fact-mult zero m = refl-≤ _
fact-mult (suc n) m = begin≤                        fact (suc n) * fact m
                      ≤e⟨ refl _ ⟩                  (suc n * fact n) * fact m
                      ≤⟨ eq1 ⟩                      ((suc n + m) * fact n) * fact m
                      ≤e⟨ assoc-* (suc n + m) _ _ ⟩ (suc n + m) * (fact n * fact m)
                      ≤⟨ eq2 ⟩                      (suc n + m) * fact (n + m)
                      ≤e⟨ refl _ ⟩                  fact (suc n + m) ≤∎
  where
    eq0 : suc n ≤ suc n + m
    eq0 = trans-≤ (eq-≤ (sym＝ (idr-+ (suc n)))) (addl-≤ {zero} (suc n) z≤n)

    eq1 : (suc n * fact n) * fact m ≤ ((suc n + m) * fact n) * fact m
    eq1 = multr-≤ (fact m) (multr-≤ (fact n) eq0)

    eq2 : (suc n + m) * (fact n * fact m) ≤ (suc n + m) * fact (n + m)
    eq2 = multl-≤ (suc n + m) (fact-mult n m)

-- rpt
rpt : ∀{A : Set} → (A → A) → ℕ → A → A
rpt f zero a = a
rpt f (suc n) a = f (rpt f n a)

twice : {A : Set} → (f : A → A) → A → A
twice f x = f (f x)

rptwice : (n : ℕ)
        → (f : Bool → Bool) → (x : Bool)
        → rpt (twice f) n (f x) ＝ f x
rptwice zero f x = refl (rpt (twice f) zero (f x))
rptwice (suc n) f x = ap (f ∘ f) ind ∙ bool-perm-fix f x
  where
    ind : rpt (twice f) n (f x) ＝ f x
    ind = rptwice n f x

-- oots is like list but with two constructors
-- let true = one, false = two
-- alternating 1s and 2s when built with prepend
data oots : Set where
  []   : oots
  _∷1_ : ℕ → oots → oots
  _∷2_ : ℕ → oots → oots

prepend : Bool → ℕ → oots → oots
prepend true  n [] = n ∷1 []
prepend false n [] = n ∷2 []
prepend true  n (m ∷2 l) = n ∷1 (m ∷2 l)
prepend false n (m ∷1 l) = n ∷2 (m ∷1 l)
prepend true  n (m ∷1 l) = (n + m) ∷1 l
prepend false n (m ∷2 l) = (n + m) ∷2 l

prepend-prepend : ∀ s n m r → prepend s (n + m) r ＝ prepend s n (prepend s m r)
prepend-prepend true n m [] = refl _
prepend-prepend true n m (x ∷1 r) = ap (λ t → t ∷1 r) (assoc-+ n m x)
prepend-prepend true n m (x ∷2 r) = refl _
prepend-prepend false n m [] = refl _
prepend-prepend false n m (x ∷1 r) = refl _
prepend-prepend false n m (x ∷2 r) = ap (λ t → t ∷2 r) (assoc-+ n m x)

-- list
expand : oots → List Bool
expand [] = []
expand (n ∷1 l) = rpt (λ l → true ∷ l) n (expand l)
expand (n ∷2 l) = rpt (λ l → false ∷ l) n (expand l)

rpt-rpt-cons : ∀ n x r b
             → rpt (_∷_ b) (n + x) (expand r)
            ＝ rpt (_∷_ b) n (rpt (_∷_ b) x (expand r))
rpt-rpt-cons zero x r b = refl _
rpt-rpt-cons (suc n) x r b = ap (λ t → b ∷ t) (rpt-rpt-cons n x r b)

expand-prepend : ∀ x n r → expand (prepend x n r) ＝ rpt (_∷_ x) n (expand r)
expand-prepend true n [] = refl _
expand-prepend true n (x ∷1 r) = rpt-rpt-cons n x r true
expand-prepend true n (x ∷2 r) = refl _
expand-prepend false n [] = refl _
expand-prepend false n (x ∷1 r) = refl _
expand-prepend false n (x ∷2 r) = rpt-rpt-cons n x r false

compress : List Bool → oots
compress [] = []
compress (x ∷ xs) = prepend x 1 (compress xs)

expand-compress : ∀ xs → expand (compress xs) ＝ xs
expand-compress [] = refl _
expand-compress (b ∷ l) = expand-prepend b 1 (compress l)
                        ∙ ap (_∷_ b) (expand-compress l)

cat : oots → oots → oots
cat [] r = r
cat (x ∷1 l) r = prepend true x (cat l r)
cat (x ∷2 l) r = prepend false x (cat l r)

cat-prepend-comm : ∀ b n xs ys → cat (prepend b n xs) ys ＝ prepend b n (cat xs ys)
cat-prepend-comm true n [] ys = refl _
cat-prepend-comm false n [] ys = refl _
cat-prepend-comm true n (x ∷1 xs) ys = prepend-prepend true n x (cat xs ys)
cat-prepend-comm false n (x ∷1 xs) ys = refl _
cat-prepend-comm true n (x ∷2 xs) ys = refl _
cat-prepend-comm false n (x ∷2 xs) ys = prepend-prepend false n x (cat xs ys)

compress-append : ∀ xs ys → compress (xs ++ ys) ＝ cat (compress xs) (compress ys)
compress-append [] ys = refl _
compress-append (x ∷ xs) ys = ap (λ t → prepend x 1 t) (compress-append xs ys)
                            ∙ sym＝ (cat-prepend-comm _ _ _ _)

data even : ℕ → Set where
  even0 : even 0
  evenS : ∀ {n} → even n → even (2 + n)

even-s : ∀ {n} → even n → (Σ m ∶ ℕ , 2 * m ＝ n)
even-s even0 =  0 , refl _
even-s {sn} (evenS {n} p) = suc (pr₁ (even-s p)) , test
  where
    m : ℕ
    m = (pr₁ (even-s p))
    test : 2 * suc m ＝ suc (suc n)
    test =
      begin 2 * suc m
      =⟨ ldistrib-*-+ 2 1 m ⟩ 2 * 1 + 2 * m
      =⟨ ap (λ t → 2 * 1 + t) (pr₂ (even-s p)) ⟩ 2 * 1 + n
      =⟨⟩ suc (suc n) ∎

data wf : oots → Set where
  empty : wf []
  e1 : ∀ n → wf (suc n ∷1 [])
  e2 : ∀ n → wf (suc n ∷2 [])
  r1 : ∀ n m r → wf (m ∷2 r) → wf (suc n ∷1 (m ∷2 r))
  r2 : ∀ n m r → wf (m ∷1 r) → wf (suc n ∷2 (m ∷1 r))

-- commute compress past (expand n::)
eq10 : ∀ n → prepend true 1 (compress (expand (n ∷1 []))) ＝ (suc n) ∷1 []
eq10 zero = refl _
eq10 (suc n) = ap (λ t → prepend true 1 t) (eq10 n)

eq11 : ∀ n → prepend false 1 (compress (expand (n ∷2 []))) ＝ (suc n) ∷2 []
eq11 zero = refl _
eq11 (suc n) = ap (λ t → prepend false 1 t) (eq11 n)

eq20 : ∀ n l
     → prepend true 1 (compress (rpt (_∷_ true) n (false ∷ l)))
     ＝ (suc n ∷1 compress (false ∷ l))
eq20 zero l with compress l
... | [] = refl _
... | x ∷1 o = refl _
... | x ∷2 o = refl _
eq20 (suc n) l = ap (λ t → prepend true 1 t) ind
  where
    ind : prepend true 1 (compress (rpt (_∷_ true) n (false ∷ l)))
        ＝ (suc n ∷1 compress (false ∷ l))
    ind = eq20 n l

eq21 : ∀ n l
     → prepend false 1 (compress (rpt (_∷_ false) n (true ∷ l)))
     ＝ (suc n ∷2 compress (true ∷ l))
eq21 zero l with compress l
... | [] = refl _
... | x ∷1 o = refl _
... | x ∷2 o = refl _
eq21 (suc n) l = ap (λ t → prepend false 1 t) ind
  where
    ind : prepend false 1 (compress (rpt (_∷_ false) n (true ∷ l)))
        ＝ (suc n ∷2 compress (true ∷ l))
    ind = eq21 n l

eq2' : ∀ n m r
     → compress (expand (suc n ∷2 (suc m ∷1 r)))
     ＝ (suc n ∷2 compress (expand (suc m ∷1 r)))
eq2' zero m r with (compress (expand (m ∷1 r)))
... | [] = refl _
... | x ∷1 _ = refl _
... | x ∷2 _ = refl _
eq2' (suc n) m r = ap (λ t → prepend false 1 t) ind
  where
    ind : compress (expand (suc n ∷2 (suc m ∷1 r)))
         ＝ (suc n ∷2 compress (expand (suc m ∷1 r)))
    ind = eq2' n m r

compress-expand : ∀ {xs} → wf xs → compress (expand xs) ＝ xs
compress-expand empty = refl _
compress-expand (e1 n) = eq10 n
compress-expand (e2 n) = eq11 n
compress-expand (r1 n (suc m) r p) = eq20 n (rpt (_∷_ false) m (expand r))
                                   ∙ ap (λ t → suc n ∷1 t) ind
  where
    ind : compress (expand (suc m ∷2 r)) ＝ (suc m ∷2 r)
    ind = compress-expand p
compress-expand (r2 n (suc m) r p) = eq2' n m r
                                   ∙ ap (λ t → suc n ∷2 t) (compress-expand p)

data subseq {A : Set} : List A → List A → Set where
  ss-empty : subseq [] []
  ss-drop : ∀ xs ys y → subseq xs ys → subseq xs (y ∷ ys)
  ss-keep : ∀ xs ys y → subseq xs ys → subseq (y ∷ xs) (y ∷ ys)

ss-refl : ∀ {A} xs → subseq {A} xs xs
ss-refl [] = ss-empty
ss-refl (x ∷ xs) = ss-keep xs xs x (ss-refl xs)
--
ss-len : ∀ {A} {xs} {ys} → subseq {A} xs ys → length xs ≤ length ys
ss-len ss-empty = z≤n
ss-len (ss-drop _ ys y test) = trans-≤ (ss-len test) (addr-≤ (length ys) z≤n)
ss-len (ss-keep xs ys y test) = s≤s (ss-len test)

ss-inv0 : ∀ {A y ys xs} → subseq {A} (y ∷ ys) xs → subseq {A} ys xs
ss-inv0 {A} {y} {ys} (ss-drop .(y ∷ ys) ys₁ y₁ p) = ss-drop ys ys₁ y₁ (ss-inv0 p)
ss-inv0 {A} {y} {ys} (ss-keep .ys ys₁ .y p) = ss-drop ys ys₁ y p

not-subseq : ∀ {A} {x} {xs} → ¬ subseq {A} (x ∷ xs) xs
not-subseq {A} {x} {xs} p = suc-not-≤ (length xs) (ss-len p)

ss-anti : ∀ {A} {xs} {ys}
        → subseq {A} xs ys → subseq {A} ys xs
        → xs ＝ ys
ss-anti ss-empty ss-empty = refl _
ss-anti (ss-drop _ ys y px) (ss-drop _ ys₁ y₁ py) = rec⊥ _ (not-subseq absurd)
  where
    ind : ys ＝ ys₁
    ind = ss-anti (ss-inv0 py) (ss-inv0 px)
    absurd : subseq (y ∷ ys₁) ys₁
    absurd = subst (λ t → subseq (y ∷ t) ys₁) ind py
ss-anti (ss-drop _ ys y px) (ss-keep .ys ys₁ .y py) = rec⊥ _ (not-subseq absurd)
  where
    ind : ys₁ ＝ ys
    ind = ss-anti (ss-inv0 px) py
    absurd : subseq (y ∷ ys) ys
    absurd = subst (λ v → subseq (y ∷ v) ys) ind px
ss-anti (ss-keep xs ys y px) (ss-drop _ .xs .y py) = rec⊥ _ (not-subseq absurd)
  where
    ind : ys ＝ xs
    ind = ss-anti (ss-inv0 py) px
    absurd : subseq (y ∷ ys) ys
    absurd = subst (subseq (y ∷ ys)) (sym＝ ind) py
ss-anti (ss-keep xs ys y px) (ss-keep .ys .xs .y py) = ap (_∷_ y) (ss-anti px py)

-- C-c C-a solves all splits
ss-trans : ∀ {A} {xs ys zs}
         → subseq {A} xs ys → subseq {A} ys zs
         → subseq {A} xs zs
ss-trans ss-empty py = py
ss-trans {A}{xs} (ss-drop _ ys y px) (ss-drop .(y ∷ ys) ys₁ y₁ py) = ss-drop xs ys₁ y₁ (ss-trans (ss-drop xs ys y px) py)
ss-trans {A}{xs} (ss-drop _ ys y px) (ss-keep .ys ys₁ .y py) = ss-drop xs ys₁ y (ss-trans px py)
ss-trans (ss-keep xs ys y px) (ss-drop .(y ∷ ys) ys₁ y₁ py) = ss-drop (y ∷ xs) ys₁ y₁ (ss-trans (ss-keep xs ys y px) py)
ss-trans (ss-keep xs ys y px) (ss-keep .ys ys₁ .y py) = ss-keep xs ys₁ y (ss-trans px py)

-- a most curious lemma avoidance, from dafny talk
drop : ∀{A} → ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

tl : ∀{A} → List A → List A
tl [] = []
tl (x ∷ xs) = xs

drop' : ∀{A} → ℕ → List A → List A
drop' 0 xs = xs
drop' (suc n) xs = tl (drop' n xs)

drop'-empty : ∀{A} → (n : ℕ) → [] ＝ drop' {A} n []
drop'-empty zero = refl _
drop'-empty (suc n) = ap tl (drop'-empty n)

drop-same : ∀{A} → (n : ℕ) → (l : List A) → drop n l ＝ drop' n l
drop-same zero l = refl _
drop-same (suc n) [] = drop'-empty (suc n)
drop-same (suc n) (x ∷ l) = drop-same n l ∙ eq n (x ∷ l)
  where
    eq : ∀{A} → (n : ℕ) → (l : List A) → drop' n (tl l) ＝ tl (drop' n l)
    eq zero l = refl _
    eq (suc n) l = ap tl (eq n l)

drop-same' : ∀{A} → (n : ℕ) → (l : List A) → drop n l ＝ drop' n l
drop-same' zero l = refl _
drop-same' (suc zero) [] = refl _
drop-same' (suc zero) (x ∷ l) = refl _
drop-same' (suc (suc n)) [] = ap (tl ∘ tl) (drop'-empty n)
drop-same' (suc (suc n)) (x ∷ l) =
  begin                                     drop (suc (suc n)) (x ∷ l)
    =⟨⟩                                     drop (suc n) l
    =⟨ drop-same' (suc n) l ⟩               drop' (suc n) l
    =⟨⟩                                     tl (drop' n l)
    =⟨ ap tl (sym＝ (drop-same' n l)) ⟩     tl (drop  n l)
    =⟨⟩                                     tl (drop  (suc n) (x ∷ l))
    =⟨ ap tl (drop-same' (suc n) (x ∷ l)) ⟩ tl (drop' (suc n) (x ∷ l))
    =⟨⟩                                     drop' (suc (suc n)) (x ∷ l)
  ∎
