import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementView

/-! # Reading all children of a step, including both quantifier clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

open private HistoryAgreement.memChild HistoryAgreement.unary HistoryAgreement.binary
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementSyntax

theorem Access.termRewrite (a : Access Γ termRead σ g i) (x : Fin n) :
    Bi Γ (stepF (σ 2) (σ 0) (σ 1) g i x) (termView (σ 2) (σ 0) (σ 1) i x) K 16384 := by
  let C := rename (two i.succ 0) DecoderLookup.child
  let Θ := C :: lift Γ
  have u : Pf Θ C 0 := get List.mem_cons_self
  have t := (a.next C).term (b:=0) (HistoryAgreement.memChild u) x.succ
  let fallback := andF (.imp (ex C) .bot) (orF (onlyF (σ 2) (σ 0) (σ 1) i x)
    (andF (empty x) (.imp (ex (onlyF (σ 2).succ (σ 0).succ (σ 1).succ i.succ 0)) .bot)))
  exact ((Bi.refl (.mem x (σ 0))).and
    (t.guardAnd.ex.or (Bi.refl fallback))).pad (by decide)

private theorem negative (a : Access Γ formulaRead σ g i)
    (p : HF.Formula (n+1)) (sm : depth p ≤ 500) (x : Fin n) :
    Bi (HistoryAgreement.unary i p :: lift Γ) (entry g.succ 0 x.succ)
      (Row.MP.sat (σ 0).succ (σ 1).succ 0 x.succ) K 12288 := by
  let C := HistoryAgreement.unary i p
  have u : Pf (C :: lift Γ) C 0 := get List.mem_cons_self
  have h := u.left (fit (by simp only [depth_and,depth]; omega))
  exact (a.next C).formula (b:=0) (pad h (by decide)) x.succ

private theorem twoSides (a : Access Γ formulaRead σ g i)
    (p : HF.Formula (n+2)) (sm : depth p ≤ 500) (x : Fin n) :
    let Δ := HistoryAgreement.binary i p :: lift (lift Γ)
    Bi Δ (entry g.succ.succ 1 x.succ.succ)
        (Row.MP.sat (σ 0).succ.succ (σ 1).succ.succ 1 x.succ.succ) K 12288 ∧
      Bi Δ (entry g.succ.succ 0 x.succ.succ)
        (Row.MP.sat (σ 0).succ.succ (σ 1).succ.succ 0 x.succ.succ) K 12288 := by
  let C := HistoryAgreement.binary i p
  have u : Pf (C :: lift (lift Γ)) C 0 := get List.mem_cons_self
  have h : price C ≤ K := fit (by simp only [C,HistoryAgreement.binary,depth_and,depth]; omega)
  have l := u.left h
  have r := (u.right h).left (fit (by simp only [depth_and,depth]; omega))
  have e := a.fresh.next C
  exact ⟨e.formula (b:=1) (pad l (by decide)) x.succ.succ,
    e.formula (b:=0) (pad r (by decide)) x.succ.succ⟩

private theorem atStack (a : Access Γ formulaRead σ g i)
    (p : HF.Formula (n+1)) (sm : depth p ≤ 500) :
    Bi (lift (lift (HistoryAgreement.unary i p :: lift Γ))) (entry g.succ.succ.succ 2 0)
      (Row.MP.sat (σ 0).succ.succ.succ (σ 1).succ.succ.succ 2 0) K 12288 := by
  let C := HistoryAgreement.unary i p
  let Δ := C :: lift Γ
  have u : Pf Δ C 0 := get List.mem_cons_self
  have h := u.left (fit (by simp only [depth_and,depth]; omega))
  have k : Pf (lift (lift Δ)) (.mem 2 i.succ.succ.succ) 512 :=
    pad ((h.subst Fin.succ).subst Fin.succ) (by decide)
  exact (a.next C).fresh.fresh.formula (b:=2) k 0

theorem Access.formulaRewrite (a : Access Γ formulaRead σ g i) (x : Fin n) :
    Bi Γ (Row.MP.step (σ 0) (σ 1) g i x) (formulaView (σ 0) (σ 1) i x) K 16384 := by
  rw [Row.MP.stepEq]
  let U := σ 0
  let D := σ 1
  let b := i
  let p := three D.succ b.succ 0
  let q := Decoder.four D.succ.succ b.succ.succ 1 0
  have neg := negative a (rename p decoder.neg) (by rw [depth_rename]; decide +kernel) x
  have h := twoSides a (rename q decoder.and) (by rw [depth_rename]; decide +kernel) x
  have o := twoSides a (rename q decoder.or) (by rw [depth_rename]; decide +kernel) x
  have i := twoSides a (rename q decoder.imp) (by rw [depth_rename]; decide +kernel) x
  have e := twoSides a (rename q decoder.iff) (by rw [depth_rename]; decide +kernel) x
  have u := atStack a (rename p decoder.all) (by rw [depth_rename]; decide +kernel)
  have v := atStack a (rename p decoder.some) (by rw [depth_rename]; decide +kernel)
  let ord := VonNeumannArithmetic.ordered (1 : Fin (n+3)) x.succ.succ.succ 0
  let mem := HF.Formula.mem 0 U.succ.succ
  have allR := ((Bi.refl mem).imp ((Bi.refl ord).imp u).all).all.guardAnd.ex
  have someR := ((Bi.refl mem).and ((Bi.refl ord).and v).ex).ex.guardAnd.ex
  have quants := allR.or someR
  have iffR := ((e.1.iff e.2).guardAnd.ex.ex).or quants
  have impR := ((i.1.imp i.2).guardAnd.ex.ex).or iffR
  have orR := ((o.1.or o.2).guardAnd.ex.ex).or impR
  have andR := ((h.1.and h.2).guardAnd.ex.ex).or orR
  have rest := neg.not.guardAnd.ex.or andR
  let atom := andF (rename (two D b) decoder.atomic) (rename (Decoder.four U D b x) decoder.value)
  exact ((Bi.refl (.mem x U)).and ((Bi.refl atom).or rest)).pad (by decide)

theorem follow (a : Pf Γ (iffF p q) 149000) (b : Bi Γ q t K 16384)
    (sp : depth p ≤ 500) (sq : depth q ≤ 500) (st : depth t ≤ 500) :
    Pf Γ (iffF p t) 150000 := by
  have k : price (iffF p q) ≤ K := fit (by rw [iffDepth]; omega)
  have first := ap (extra p (a.left k)) (get (d:=0) List.mem_cons_self)
  have x := (b.push p).use first (fit (by rw [depth]; omega))
  have y := (b.symm.push t).use (get (d:=0) List.mem_cons_self)
    (fit (by rw [depth]; omega))
  have l : Pf Γ (.imp p t) 149028 :=
    x.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have r : Pf Γ (.imp t p) 149027 :=
    (ap (extra t (a.right k)) y).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (l.andI r (fit (by simp only [depth_and,depth]; omega))) (by decide)

theorem mapIff (ρ : Fin n → Fin m) (p q : HF.Formula n) :
    rename ρ (iffF p q) = iffF (rename ρ p) (rename ρ q) := by
  simp only [iffF,Line.rename_and,rename]

theorem Access.termCompute (a : Access Γ termRead σ g i) (x : Fin n) :
    Pf Γ (iffF (readF (σ 2) (σ 0) (σ 1) i x) (termView (σ 2) (σ 0) (σ 1) i x)) 150000 :=
  follow (a.base.termCompute (σ:=σ) (g:=g) a.lawAt a.num x) (a.termRewrite x)
    ((DecoderLookup.readDepth ..).le.trans (by decide))
    ((DecoderLookup.stepDepth ..).le.trans (by decide)) (termViewDepth ..)

theorem Access.formulaCompute (a : Access Γ formulaRead σ g i) (x : Fin n) :
    Pf Γ (iffF (Row.MP.sat (σ 0) (σ 1) i x) (formulaView (σ 0) (σ 1) i x)) 150000 :=
  follow (a.base.formulaCompute (σ:=σ) (g:=g) a.lawAt a.num x) (a.formulaRewrite x)
    ((Row.MP.satDepth ..).le.trans (by decide))
    ((Row.MP.stepDepth ..).le.trans (by decide)) (formulaViewDepth ..)

/-- No separation witness or external graph is needed at the call site. -/
theorem Ground.termEquation (a : Ground Γ U) (ni : Pf Γ (number i) 512) (L s x : Fin n) :
    Pf Γ (iffF (readF L U s i x) (termView L U s i x)) 150048 := by
  let σ := Decoder.four U s L L
  apply Ground.withGraph (σ:=σ) (d:=150000) a paidTerm
  · rw [iffDepth,DecoderLookup.readDepth]
    have z := termViewDepth L U s i x
    omega
  intro m Δ ρ e b g h
  have v := carry e ni
  rw [Line.rename_number] at v
  rw [mapIff,renameRead,termViewMap]
  have r : Access Δ termRead (ρ ∘ σ) g (ρ i) := ⟨b,h,v⟩
  exact r.termCompute (ρ x)

/-- Every recursive formula occurrence now uses the original satisfaction relation.
The two quantifier clauses retain the actual stack extension. -/
theorem Ground.formulaEquation (a : Ground Γ U) (ni : Pf Γ (number i) 512) (D x : Fin n) :
    Pf Γ (iffF (Row.MP.sat U D i x) (formulaView U D i x)) 150048 := by
  let σ := Decoder.four U D D D
  apply Ground.withGraph (σ:=σ) (d:=150000) a paidFormula
  · rw [iffDepth,Row.MP.satDepth]
    have z := formulaViewDepth U D i x
    omega
  intro m Δ ρ e b g h
  have v := carry e ni
  rw [Line.rename_number] at v
  rw [mapIff,Row.MP.satMap,formulaViewMap]
  have r : Access Δ formulaRead (ρ ∘ σ) g (ρ i) := ⟨b,h,v⟩
  exact r.formulaCompute (ρ x)

theorem Ground.lineEquation (a : Ground Γ U) (ni : Pf Γ (number i) 512) (D x : Fin n) :
    Pf Γ (iffF (rename (Decoder.four U D i x) Line.satF) (formulaView U D i x)) 150048 := by
  rw [Row.MP.satAt]
  exact a.formulaEquation ni D x

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
