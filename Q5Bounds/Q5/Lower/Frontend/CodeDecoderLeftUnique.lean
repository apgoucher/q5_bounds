import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitGraph
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticUniqueness

/-! # Aligning product and sum witnesses with prescribed outputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open GroundMatrix.Terms

abbrev Compare (Γ : List (HF.Formula n)) :=
  Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ

theorem uniqueLaw {v : HF.Formula 0} (A : Data Γ) (C : Compare Γ)
    (p : Pf Iteration.assumptions v d) : Pf Γ (Order.closed n v) d := by
  apply (p.subst (Fin.elim0 : Fin 0 → Fin n)).weaken
  intro u h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have E := A.basis.env
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A.seed
  · exact C
  · exact E.r
  · exact E.s
  · exact E.t
  · exact E.m
  · exact E.ext
  · exact E.pair

theorem sameAdd (A : Data Γ) (C : Compare Γ)
    (g : Pf Γ (plus x y u) 22000) (h : Pf Γ (plus x y v) 48) :
    Pf Γ (.eq u v) 22002 := by
  have a := uniqueLaw A C (Iteration.pureAdd Iteration.addNext)
  let σ : Fin 4 → Fin n := Fin.cases v (three u y x)
  have w := Deriv.specialiseBlock (n:=0) (m:=4) (ρ:=Fin.elim0)
    (p:=.imp (plus 3 2 1) (.imp (plus 3 2 0) (.eq 1 0))) a σ (fun i => i.elim0)
    (by simp only [depth,price,Unpair.plusDepth]; decide)
  simp only [rename,Line.rename_plus] at w
  exact ap (ap w g) h

theorem sameMul (A : Data Γ) (C : Compare Γ)
    (g : Pf Γ (prodF x y u) 48) (h : Pf Γ (prodF x y v) 48) :
    Pf Γ (.eq u v) 17322 := by
  have a := uniqueLaw A C ((Iteration.pureMul Iteration.mulNext).inlineProof
    (Iteration.pureAdd Iteration.addNext))
  let σ : Fin 4 → Fin n := Fin.cases v (three u y x)
  have w := Deriv.specialiseBlock (n:=0) (m:=4) (ρ:=Fin.elim0)
    (p:=.imp (prodF 3 2 1) (.imp (prodF 3 2 0) (.eq 1 0))) a σ (fun i => i.elim0)
    (by simp only [depth,price,Unpair.prodDepth]; decide)
  simp only [rename,Line.rename_prod] at w
  exact ap (ap w g) h

theorem moveSum (E : Env Γ) (l : Pf Γ (.eq t u) 17322) (g : Pf Γ (plus t i v) 48) :
    Pf Γ (plus u i v) 22000 := by
  have h : AddAdvance.Agree Γ (three t i v) (three u i v) 18000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))
    · exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
    · exact ⟨pad (E.refl i) (by decide),pad (E.refl i) (by decide)⟩
    exact ⟨pad (E.refl v) (by decide),pad (E.refl v) (by decide)⟩
  have a := congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at a
  exact pad (ap a g) (by decide)

theorem moveProduct (E : Env Γ) (l : Pf Γ (.eq t u) 22002) (g : Pf Γ (prodF b i t) 48) :
    Pf Γ (prodF b i u) 26000 := by
  have h : AddAdvance.Agree Γ (three b i t) (three b i u) 23000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))
    · exact ⟨pad (E.refl b) (by decide),pad (E.refl b) (by decide)⟩
    · exact ⟨pad (E.refl i) (by decide),pad (E.refl i) (by decide)⟩
    exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
  have a := congrFull E (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide) _ _ h (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at a
  exact pad (ap a g) (by decide)

theorem align (A : Data Γ) (C : Compare Γ)
    (m : Pf Γ (prodF x i t) 48) (a : Pf Γ (plus t i u) 48)
    (p : Pf Γ (prodF x i r) 48) (q : Pf Γ (plus r i s) 48)
    (g : Pf Γ (prodF b i s) 48) : Pf Γ (prodF b i u) 26000 :=
  moveProduct A.basis.env (sameAdd A C (moveSum A.basis.env (sameMul A C p m) q) a) g

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
