import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreement

/-! # Agreement of histories for term evaluation and the logical decoder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open GuardRewrite (Bi lift)
open DecoderLookup (stepF histF child onlyF)
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (two)
variable {L s : Fin n}

private theorem memChild (h : Pf Γ (rename (two b c) child) 0) :
    Pf Γ (.mem c b) 512 := by
  have z : price (rename (two b c) child) ≤ K := fit (by rw [depth_rename,DecoderLookup.childDepth]; decide)
  exact pad (h.left z) (by decide)

theorem termStep (pr : Previous Γ g f b) (L U s x : Fin n) :
    Bi Γ (stepF L U s g b x) (stepF L U s f b x) K 16384 := by
  let C := rename (two b.succ 0) child
  let Θ := C :: lift Γ
  have u : Pf Θ C 0 := get List.mem_cons_self
  have t := (Previous.push (Previous.fresh pr) C) (Force.sameContext Θ) (c:=0) (memChild u) x.succ
  let fallback := andF (.imp (ex C) .bot) (orF (onlyF L U s b x)
    (andF (empty x) (.imp (ex (onlyF L.succ U.succ s.succ b.succ 0)) .bot)))
  exact ((Bi.refl (.mem x U)).and
    (t.guardAnd.ex.or (Bi.refl fallback))).pad (by decide)

open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem renameTerm (ρ : Fin n → Fin m) (L U s g b x : Fin n) :
    rename ρ (stepF L U s g b x) = stepF (ρ L) (ρ U) (ρ s) (ρ g) (ρ b) (ρ x) := by
  simp only [stepF,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map]
  rfl

def termBody (L U s g : Fin n) :=
  stepF L.succ.succ U.succ.succ s.succ.succ g.succ.succ 1 0

theorem termLocal (L U s g f : Fin n) :
    Local g f (termBody L U s g) (termBody L U s f) := by
  intro m Δ ρ b y prev
  rw [termBody,termBody,renameTerm,renameTerm]
  exact termStep prev (ρ L) (ρ U) (ρ s) y

theorem termAgreement (env : Order.EqEnv Γ)
    (region : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (histF L U s g i) d) (r : Pf Γ (histF L U s f i) d) :
    Pf Γ (atPoint g f b) (max d e + 65536) :=
  compareAt env region inputs ni bi (g:=g) (f:=f)
    (P:=termBody L U s g) (Q:=termBody L U s f)
    l r (by rw [termBody,DecoderLookup.stepDepth]; decide)
    (by rw [termBody,DecoderLookup.stepDepth]; decide) (termLocal L U s g f)

/-! ## Agreement for the actual eight decoder clauses -/

open SetArithmetic (three)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
open private Q5Bounds.Frontend.Source.Forcing.Decoder.test from Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic
variable {D : Fin n}

private def unary (b : Fin n) (p : HF.Formula (n+1)) := andF (.mem 0 b.succ) p

private def binary (b : Fin n) (p : HF.Formula (n+2)) :=
  andF (.mem 1 b.succ.succ) (andF (.mem 0 b.succ.succ) p)

private theorem one (pr : Previous Γ g f b) (p : HF.Formula (n+1)) (sm : depth p ≤ 500) :
    ∀ x : Fin (n+1), Bi (unary b p :: lift Γ) (entry g.succ 0 x) (entry f.succ 0 x) K 8192 := by
  let Δ := unary b p :: lift Γ
  have v : Pf Δ (unary b p) 0 := get List.mem_cons_self
  have w := v.left (fit (by simp only [depth_and,depth]; omega))
  exact (Previous.push (Previous.fresh pr) (unary b p)) (Force.sameContext Δ) (c:=0) (pad w (by decide))

private theorem twoChildren (pr : Previous Γ g f b) (p : HF.Formula (n+2)) (sm : depth p ≤ 500)
    (x : Fin n) :
    let Δ := binary b p :: lift (lift Γ)
    Bi Δ (entry g.succ.succ 1 x.succ.succ) (entry f.succ.succ 1 x.succ.succ) K 8192 ∧
    Bi Δ (entry g.succ.succ 0 x.succ.succ) (entry f.succ.succ 0 x.succ.succ) K 8192 := by
  let Δ := binary b p :: lift (lift Γ)
  have v : Pf Δ (binary b p) 0 := get List.mem_cons_self
  have h : price (binary b p) ≤ K := fit (by simp only [binary,depth_and,depth]; omega)
  have l := v.left h
  have r := (v.right h).left (fit (by simp only [depth_and,depth]; omega))
  have prev : Previous Δ g.succ.succ f.succ.succ b.succ.succ := Previous.push (Previous.fresh (Previous.fresh pr)) (binary b p)
  exact ⟨prev (Force.sameContext Δ) (c:=1) (pad l (by decide)) _,
    prev (Force.sameContext Δ) (c:=0) (pad r (by decide)) _⟩

private theorem underStack (pr : Previous Γ g f b) (p : HF.Formula (n+1))
    (sm : depth p ≤ 500) :
    Bi (lift (lift (unary b p :: lift Γ)))
      (entry g.succ.succ.succ 2 0) (entry f.succ.succ.succ 2 0) K 8192 := by
  let Δ := unary b p :: lift Γ
  have v : Pf Δ (unary b p) 0 := get List.mem_cons_self
  have w := v.left (fit (by simp only [depth_and,depth]; omega))
  have k : Pf (lift (lift Δ)) (.mem 2 b.succ.succ.succ) 512 :=
    pad ((w.subst Fin.succ).subst Fin.succ) (by decide)
  have q : Previous (lift (lift Δ)) g.succ.succ.succ f.succ.succ.succ b.succ.succ.succ :=
    Previous.fresh (Previous.fresh (Previous.push (Previous.fresh pr) (unary b p)))
  exact q (Force.sameContext _) (c:=2) k 0

/-- All eight cases are rewrites of the actual decoder expression. -/
theorem formulaStep (pr : Previous Γ g f b) (U D x : Fin n) :
    Bi Γ (Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder U D g b x) (Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder U D f b x) K 16384 := by
  let p := three D.succ b.succ 0
  let q := Decoder.four D.succ.succ b.succ.succ 1 0
  have neg := one pr (rename p decoder.neg) (by rw [depth_rename]; decide +kernel) x.succ
  have a := twoChildren pr (rename q decoder.and) (by rw [depth_rename]; decide +kernel) x
  have o := twoChildren pr (rename q decoder.or) (by rw [depth_rename]; decide +kernel) x
  have i := twoChildren pr (rename q decoder.imp) (by rw [depth_rename]; decide +kernel) x
  have e := twoChildren pr (rename q decoder.iff) (by rw [depth_rename]; decide +kernel) x
  have u := underStack pr (rename p decoder.all) (by rw [depth_rename]; decide +kernel)
  have v := underStack pr (rename p decoder.some) (by rw [depth_rename]; decide +kernel)
  let ord := VonNeumannArithmetic.ordered (1 : Fin (n+3)) x.succ.succ.succ 0
  let mem := HF.Formula.mem 0 U.succ.succ
  have allR := ((Bi.refl mem).imp ((Bi.refl ord).imp u).all).all.guardAnd.ex
  have someR := ((Bi.refl mem).and ((Bi.refl ord).and v).ex).ex.guardAnd.ex
  have quants := allR.or someR
  have iffR := ((e.1.iff e.2).guardAnd.ex.ex).or quants
  have impR := ((i.1.imp i.2).guardAnd.ex.ex).or iffR
  have orR := ((o.1.or o.2).guardAnd.ex.ex).or impR
  have andR := ((a.1.and a.2).guardAnd.ex.ex).or orR
  have rest := neg.not.guardAnd.ex.or andR
  let atom := andF (rename (two D b) decoder.atomic) (rename (Decoder.four U D b x) decoder.value)
  exact ((Bi.refl (.mem x U)).and ((Bi.refl atom).or rest)).pad (by decide)

theorem renameFormula (ρ : Fin n → Fin m) (L : Decoder) (U D g b x : Fin n) :
    rename ρ (Q5Bounds.Frontend.Source.Forcing.Decoder.test L U D g b x) = Q5Bounds.Frontend.Source.Forcing.Decoder.test L (ρ U) (ρ D) (ρ g) (ρ b) (ρ x) := by
  simp only [Q5Bounds.Frontend.Source.Forcing.Decoder.test,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.three_map,Decoder.four_map]
  rfl

def formulaBody (U D g : Fin n) :=
  Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder U.succ.succ D.succ.succ g.succ.succ 1 0

theorem formulaLocal (U D g f : Fin n) :
    Local g f (formulaBody U D g) (formulaBody U D f) := by
  intro m Δ ρ b y prev
  rw [formulaBody,formulaBody,renameFormula,renameFormula]
  exact formulaStep prev (ρ U) (ρ D) y

theorem formulaSmall (U D g : Fin n) : depth (formulaBody U D g) ≤ 500 := by
  let ρ : Fin 5 → Fin (n+2) := Fin.cases U.succ.succ
    (Decoder.four D.succ.succ g.succ.succ 1 0)
  have h := depth_rename ρ (Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder 0 1 2 3 4)
  rw [renameFormula] at h
  exact h.le.trans (by decide +kernel)

abbrev syntaxRec := decoder.recursion (fun _ _ : Unit => False)

theorem formulaAgreement (env : Order.EqEnv Γ)
    (region : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (syntaxRec.historyF U D g i) d) (r : Pf Γ (syntaxRec.historyF U D f i) d) :
    Pf Γ (atPoint g f b) (max d e + 65536) :=
  compareAt env region inputs ni bi (g:=g) (f:=f)
    (P:=formulaBody U D g) (Q:=formulaBody U D f)
    l r (formulaSmall ..) (formulaSmall ..) (formulaLocal U D g f)

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
