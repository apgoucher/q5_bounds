import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagNumerals

/-! # Exposing the exact operands of a parser test

All three test shapes are existential. Keep the caller's conclusion
independent of the opened witnesses. A binary test gives two pair
equations, first the outer tag and payload, then the two children at
that very payload. Equalities between payloads can therefore be used
before returning through the existential scopes.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

theorem size (x y z : Fin n) : depth (pairF x y z) = 141 := by
  change depth (.imp (.imp (DecoderArithmetic.Unpair.lower x y z) .bot)
    (DecoderArithmetic.Unpair.upper x y z)) = 141
  simp only [depth,DecoderArithmetic.Unpair.lowerDepth,DecoderArithmetic.Unpair.upperDepth]
  rfl

theorem mapPair (h : Force.extend f Γ Δ) (a : Pf Γ (pairF x y z) d) :
    Pf Δ (pairF (f x) (f y) (f z)) d := by
  have t := carry h a
  rw [Line.rename_pair] at t
  exact t

variable {k : Nat}

theorem mapLit (h : Force.extend f Γ Δ) (a : Pf Γ (numeralF x k) d) :
    Pf Δ (numeralF (f x) k) d := by
  have t := carry h a
  rw [Line.rename_num] at t
  exact t

theorem mapTag (h : Force.extend f Γ Δ) (a : Pf Γ (tagged k c x) d) :
    Pf Δ (tagged k (f c) (f x)) d := by
  have t := carry h a
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair] at t
  exact t

theorem tagSize (hk : k ≤ 28) (c x : Fin n) : depth (tagged k c x) ≤ 810 := by
  rw [tagged,depth_ex,depth_and,size]
  have := Recognize.numeralSize (i:=k) (by omega) (0 : Fin (n+1))
  omega

def binary (k : Nat) (c x y : Fin n) :=
  ex (andF (pairF x.succ y.succ 0) (tagged k c.succ 0))

theorem unaryEq (D c x : Fin n) (k : Nat) :
    rename (three D c x) (unaryF k) = tagged k c x := by
  rw [unaryF,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem binaryEq (D c x y : Fin n) (k : Nat) :
    rename (Decoder.four D c x y) (binaryF k) = binary k c x y := by
  rw [binaryF,Line.rename_ex,Line.rename_and,Line.rename_pair,tagged,
    Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem readEq (D c x y : Fin n) : readImp D c x y = binary 7 c x y :=
  binaryEq D c x y 7

theorem openTag (hk : k ≤ 28) (a : Pf Γ (tagged k c x) d)
    (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (numeralF t k) 24 → Pf Δ (pairF t (f x) (f c)) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d e + 48) := by
  let q := andF (numeralF 0 k) (pairF 0 x.succ c.succ)
  have t := tagSize hk c x
  rw [tagged,depth_ex] at t
  have r : price q ≤ K := fit (by unfold q; omega)
  have w : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  exact a.exE (child (bind Γ q) 0 (w.left r) (w.right r)) (room (tagSize hk c x |>.trans (by decide)))
    (room (sm.trans (by decide)))

theorem wrapped (hk : k ≤ 28) {r : HF.Formula (n+1)} (sr : depth r ≤ 200)
    (a : Pf Γ (ex (andF r (tagged k c.succ 0))) d) (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin (n+1) → Fin m},
      Force.extend f (Γ.map (rename Fin.succ)) Δ → ∀ t,
      Pf Δ (numeralF t k) 24 → Pf Δ (pairF t (f 0) (f c.succ)) 24 →
      Pf Δ (rename f r) 24 → Pf Δ (rename f (rename Fin.succ p)) e) :
    Pf Γ p (max d (max 24 e + 48)+48) := by
  let q := andF r (tagged k c.succ 0)
  have t : depth q ≤ 820 := by
    unfold q
    rw [depth_and]
    have := tagSize hk c.succ 0
    omega
  have roomq : price q ≤ K := fit (t.trans (by decide))
  have w : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  have h₁ : Pf (q :: Γ.map (rename Fin.succ)) (tagged k c.succ 0) 24 := w.right roomq
  have h₂ : Pf (q :: Γ.map (rename Fin.succ)) r 24 := w.left roomq
  refine a.exE (q:=p) (e:=max 24 e + 48) ?_ (room (by rw [depth_ex]; change depth q + 3 ≤ 4000; omega)) (room (sm.trans (by decide)))
  refine openTag (p:=rename Fin.succ p) (e:=e) hk h₁ (by rw [depth_rename]; exact sm) ?_
  intro m Δ f h z v u
  exact child (Force.comp (Force.addContext _ q) h) z v u (carry h h₂)

theorem openCode (hk : k ≤ 28) (a : Pf Γ (binary k c x y) d)
    (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t s, Pf Δ (numeralF t k) 24 → Pf Δ (pairF t s (f c)) 24 →
      Pf Δ (pairF (f x) (f y) s) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 e + 48)+48) := by
  refine wrapped (p:=p) (c:=c) (r:=pairF x.succ y.succ 0) (e:=e) hk
    (by rw [size]; decide) a sm ?_
  intro m Δ f h l u v z
  rw [Line.rename_pair] at z
  rw [Line.rename_comp]
  have t : Force.extend (f ∘ Fin.succ) Γ Δ :=
    Force.comp (f:=Fin.succ) (fun _ h' => List.mem_map_of_mem h') h
  exact child t l (f 0) u v z

theorem openAtom (hk : k ≤ 28) (a : Pf Γ (tagF k c) d)
    (sm : depth p ≤ 2000)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t s, Pf Δ (numeralF t k) 24 → Pf Δ (pairF t s (f c)) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 e + 48)+48) := by
  refine wrapped (p:=p) (c:=c) (r:=number 0) (e:=e) hk
    (by rw [DecoderLookup.numberDepth]; decide) a sm ?_
  intro m Δ f h l u v _
  rw [Line.rename_comp]
  have t : Force.extend (f ∘ Fin.succ) Γ Δ :=
    Force.comp (f:=Fin.succ) (fun _ h' => List.mem_map_of_mem h') h
  exact child t l (f 0) u v

end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
