import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareOrder

/-! # Filling the verifier fields at a prepared condition

The site laws concern arbitrary conditions. The forced foundation rule
only needs the five fixed names and the condition. In particular neither
law sees the prepared row, the active line, or the readout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and)
open private siteDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData

def onNames (p : Form) : Form :=
  valid.imp ((live 4).imp ((live 5).imp ((live 6).imp ((live 7).imp ((live 8).imp p)))))

structure Laws (Ω : List (HF.Formula 1)) : Prop where
  force : Force.Laws (rename (three 1 2 3) Link.orderF :: raised Ω) ⟨1,2,3⟩
  foundation : Proof (site :: raised Ω) (onNames induction) H

variable {Γ : List Form} {Ω : List (HF.Formula 1)} {p : Form} {d : Nat}

private theorem useNames (h : Proof Γ (onNames p) H) (a : Proof Γ valid 192)
    (x : Proof Γ fixedNames 192) (last : Proof Γ (live 8) 192) :
    Proof Γ p (H+6) := by
  have b := x.left (by decide)
  have rest := x.right (by decide)
  have c := rest.left (by decide)
  have t := rest.right (by decide)
  have e := t.left (by decide)
  have f := t.right (by decide)
  exact ((((((h.mp a).mp b).mp c).mp e).mp f).mp last).enlarge (by decide) (by decide)

private theorem addSite (u : Proof (prepared :: Γ) p d) :
    Proof (site :: prepared :: Γ) p d :=
  u.weaken fun _ h => .tail _ h

private theorem addPrepared (u : Proof (site :: Γ) p d) :
    Proof (site :: prepared :: Γ) p d := by
  apply u.weaken
  intro v h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact .tail _ (.tail _ h)

theorem Laws.fields (L : Laws Ω) :
    Fields (site :: prepared :: raised Ω) (H+6) := by
  have facts : Facts (prepared :: raised Ω) 192 := openRow
  obtain ⟨r,t⟩ := orderTests L.force
  have edge := conditionEdge (addPrepared r) (addSite facts.condition)
  have ind := useNames (addPrepared L.foundation) (addSite facts.condition)
    (addSite facts.fixed) (addSite facts.i)
  exact ⟨(addSite facts.condition).enlarge le_rfl (by decide),edge.enlarge le_rfl (by decide),
    (addSite facts.i).enlarge le_rfl (by decide),(addSite facts.j).enlarge le_rfl (by decide),
    (addSite facts.s).enlarge le_rfl (by decide),ind,(addSite facts.out).enlarge le_rfl (by decide),
    (addPrepared r).enlarge le_rfl (by decide),(addPrepared t).enlarge le_rfl (by decide),
    (addSite facts.data).enlarge le_rfl (by decide),(addSite facts.check).enlarge le_rfl (by decide)⟩

private theorem discharge {p q : Form} (a : Proof Γ p 192)
    (b : Proof (p :: Γ) q (H+6+240))
    (s : price p + 128 ≤ K) (t : price q + 128 ≤ K) : Proof Γ q (H+249) := by
  apply (a.cut b).enlarge
  · simp only [price,depth] at s t ⊢; omega
  · decide

theorem Laws.openTests (L : Laws Ω) :
    Proof (prepared :: raised Ω) Link.testsF (H+249) := by
  exact discharge openRow.order L.fields.join (Assembly.cap siteDepth (by decide)) testsPrice

end Q5Bounds.Frontend.SetProof.Prepare
end
