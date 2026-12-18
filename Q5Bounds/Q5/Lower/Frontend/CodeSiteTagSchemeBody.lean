import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAddress

/-! # Reading a statement or a body transfer from a semantic row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

theorem bodyUse (h : Pf Γ (body k U T D z a b) d)
    (w : Pf Γ (agrees k U T s t z) e) :
    Pf Γ (payload true U T D s t a b) (max d e+10) := by
  have sz := bodySize k U T D z a b
  have u := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  rw [body,depth] at sz
  have v := (u.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,agreesMap,payloadMap] at v
  exact pad (ap v w) (by omega)

private theorem twoSlots {P Q : HF.Formula (n+2)}
    (h : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) Q d)
    (sm : depth (.all (.all (.imp P Q))) ≤ 200) :
    Pf Γ (.all (.all (.imp P Q))) (d+10) := by
  apply h.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,Strong.K] at sm ⊢
  omega

theorem bodyIntro (action : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s t,
    Pf Δ (agrees k (g U) (g T) s t (g z)) 0 →
    Pf Δ (payload true (g U) (g T) (g D) s t (g a) (g b)) d) :
    Pf Γ (body k U T D z a b) (d+10) := by
  let P := agrees k U.succ.succ T.succ.succ 1 0 z.succ.succ
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H P)
  have a₁ := action j 1 0 (get List.mem_cons_self)
  exact twoSlots a₁ ((bodySize k U T D z a b).trans (by decide))

theorem validUse (h : Pf Γ (valid U D a) d) (live : Pf Γ (.mem s U) e) :
    Pf Γ (sat U D a s) (max d e + 4) := by
  have v := (h.allE s).enlarge (max_le le_rfl (fit ((validSize ..).le.trans (by decide)))) le_rfl
  rw [rename,rename,satMap] at v
  exact pad (ap v live) (by omega)

theorem validIntro (action : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s, Pf Δ (.mem s (g U)) 0 → Pf Δ (sat (g U) (g D) (g a) s) d) :
    Pf Γ (valid U D a) (d+8) := by
  let P := HF.Formula.mem 0 U.succ
  have p := action (Strong.bind Γ P) 0 (get List.mem_cons_self)
  apply p.impI.allI.enlarge _ (by omega)
  simp only [price,P,max_le_iff,depth,satDepth,Strong.K]
  decide

theorem unpack (u : Pf Γ (agrees k U T s t z) 0) :
    Pf Γ (.mem s U) 24 ∧ Pf Γ (.mem t U) 48 ∧ Pf Γ (window k T s t z) 48 := by
  have sz := windowSize k T s t z
  have v := u.right (fit ((agreesSize ..).trans (by decide)))
  have sm := fit (show depth (andF (.mem t U) (window k T s t z)) ≤ 4000 by
    rw [depth_and,depth];omega)
  exact ⟨u.left (fit ((agreesSize ..).trans (by decide))), v.left sm,v.right sm⟩

theorem branchUse (u : Pf Γ (row false U T D z a b) d)
    (tag : Pf Γ (MP.Tag.binary (if k then 1 else 0) z i j) e) :
    Pf Γ (body k U T D j a b) (max d e + 40) := by
  have w : Pf Γ (branch k U T D z a b) (d+24) := by
    have sz := fit ((rowSize false U T D z a b).trans (by decide))
    cases k
    · exact u.left sz
    · exact u.right sz
  have sz := branchSize k U T D z a b
  have p := (w.allE i).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at p
  have q := (p.allE j).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    simp only [branch,depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,binaryMap,bodyMap] at q
  exact pad (ap q tag) (by omega)

theorem branchIntro (action : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i j, Pf Δ (MP.Tag.binary (if k then 1 else 0) (g z) i j) 0 →
      Pf Δ (body k (g U) (g T) (g D) j (g a) (g b)) d) :
    Pf Γ (branch k U T D z a b) (d+10) := by
  let P := MP.Tag.binary (if k then 1 else 0) z.succ.succ 1 0
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H P)
  have r := action j 1 0 (get List.mem_cons_self)
  exact twoSlots r (branchSize k U T D z a b)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
