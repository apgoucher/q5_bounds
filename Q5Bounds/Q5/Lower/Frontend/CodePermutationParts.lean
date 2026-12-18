import Q5Bounds.Q5.Lower.Frontend.CodePermutationStep

/-! # Equality and descent through components of ordered pairs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

variable {i j r s : Fin n}

private theorem included (a : Pf Γ (doubleton x y z) d) (b : Pf Γ (doubleton x y w) e) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 z.succ) (.mem 0 w.succ)) (max d e+31) := by
  have p := a.fresh.enlarge (max_le le_rfl (show _ ≤ K from of_decide_eq_true rfl)) le_rfl
  have q := b.fresh.enlarge (max_le le_rfl (show _ ≤ K from of_decide_eq_true rfl)) le_rfl
  have l := p.left (of_decide_eq_true rfl)
  have k := q.right (of_decide_eq_true rfl)
  let A := HF.Formula.mem 0 z.succ
  have m : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  exact (ap (extra A k) (ap (extra A l) m)).impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem doubles (E : EqEnv Γ) (ext : Ext Γ)
    (a : Pf Γ (doubleton x y z) 48) (b : Pf Γ (doubleton u v w) 48)
    (l : Pf Γ (.eq x u) d) (k : Pf Γ (.eq y v) d) :
    Pf Γ (.eq z w) (d+12500) := by
  have a' : Pf Γ (doubleton u v z) (max d 48+12200) :=
    changeTwo E (doubleton (0 : Fin 3) 1 2) (by decide) (fun _ => z) l k a
  have p := (included a' b).andI (included b a') (of_decide_eq_true rfl)
  have ax : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp ext
  exact (((ax.allE z).allE w).mp (Deriv.allI (Δ:=Γ) p)).enlarge (of_decide_eq_true rfl) (by omega)

theorem byParts (a : Pf Γ (ordered x y z) d) (q : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i j, Order.Parts Δ (f x) (f y) (f z) i j → Pf Δ (rename f Q) e) :
    Pf Γ Q (max d e+96) := by
  apply openPair a (of_decide_eq_true rfl) q
  intro Θ u h
  have k := h.right (of_decide_eq_true rfl)
  exact body u 1 0 ⟨pad (h.left (of_decide_eq_true rfl)) (by decide),
    k.left (of_decide_eq_true rfl), k.right (of_decide_eq_true rfl)⟩

theorem carryParts (h : Order.Parts Γ x y z i j) (k : Force.extend f Γ Δ) :
    Order.Parts Δ (f x) (f y) (f z) (f i) (f j) :=
  ⟨carry k h.singleton,carry k h.both,carry k h.outer⟩

theorem pairsEq (E : EqEnv Γ) (ext : Ext Γ)
    (a : Pf Γ (ordered x y z) 512) (b : Pf Γ (ordered u v w) 512)
    (l : Pf Γ (.eq x u) d) (k : Pf Γ (.eq y v) d) :
    Pf Γ (.eq z w) (d+25500) := by
  apply pad (byParts (Q:=.eq z w) a (of_decide_eq_true rfl) (e:=d+25200) ?_) (by omega)
  intro m Δ f i a₁ a₂ p
  have h : Pf Δ (ordered (f u) (f v) (f w)) 512 := carry i b
  apply pad (byParts (Q:=.eq (f z) (f w)) h (of_decide_eq_true rfl) (e:=d+25000) ?_) (by omega)
  intro o Θ g j b₁ b₂ q
  have e := E.map (comp i j)
  have v' := ext.map (comp i j)
  have r := carryParts p j
  have l' := carry (comp i j) l
  have k' := carry (comp i j) k
  have s := doubles e v' r.singleton q.singleton l' l'
  have t := doubles e v' r.both q.both l' k'
  exact doubles e v' r.outer q.outer s t

theorem descendParts {a : Nat} (s : a ≤ 2) (E : EqEnv Γ)
    (h : Pf Γ (layer (a+2) G z) (1024+d)) (o : Pf Γ (ordered x y z) 512) :
    Pf Γ (layer a G x) (1024+d+300) ∧ Pf Γ (layer a G y) (1024+d+300) := by
  have b : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i j, Order.Parts Δ (f x) (f y) (f z) i j → Pf Δ (layer (a+1) (f G) j) (1024+d+108) := by
    intro m Δ f k i j q
    have r := carry k h
    rw [renLayer] at r
    exact pad (dropOne (i:=a+1) (by omega) r ((E.map k).rightMem q.outer)) (by omega)
  constructor
  · apply pad (byParts (Q:=layer a G x) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).leftMem q.both)) (by omega)
  · apply pad (byParts (Q:=layer a G y) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).rightMem q.both)) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
