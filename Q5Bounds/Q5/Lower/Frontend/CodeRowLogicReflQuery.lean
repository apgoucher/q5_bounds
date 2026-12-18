import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk

/-! # Every term and instance present in the equality axiom is requested -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Special (Query)

theorem termQuery (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0) (sel : x = X ∨ x = Y) :
    Query Γ f 0 x x x := by
  refine ⟨by decide,⟨25, by decide, by decide, tag⟩,?_⟩
  intro m Δ g e A L O l D M c o r line a no lit so
  have name := mapLit e tag
  have read := h.map e
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay read
  have b := (a.below A r.nl (AddSeed.pad line.head (by decide)) r.head).2
  obtain ⟨sx,sy,sz,sw⟩ := data.bounds A r.nl a.right b
  have choose : g x = g X ∨ g x = g Y := sel.imp (congrArg g) (congrArg g)
  have small : Trail.Small Δ L (g x) (2^230) := by
    rcases choose with eq|eq
    · exact eq.symm ▸ sx
    · exact eq.symm ▸ sy
  refine ⟨g X,g Y,g Z,g W,⟨so,so,small,small,sx,sy,sz,sw⟩,?_⟩
  exact askTerm (f:=g ∘ f) A read name line.label a.right
    (AddSeed.pad no (by decide)) (AddSeed.pad lit (by decide)) choose

theorem formQuery (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (sel : (x = X ∧ y = Z) ∨ (x = Y ∧ y = W)) :
    Query Γ f 1 x (f 4) y := by
  refine ⟨by decide,⟨25, by decide, by decide, tag⟩,?_⟩
  intro m Δ g e A L O l D M c o r line a no lit so
  have name := mapLit e tag
  have read := h.map e
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay read
  have b := (a.below A r.nl (AddSeed.pad line.head (by decide)) r.head).2
  obtain ⟨sx,sy,sz,sw⟩ := data.bounds A r.nl a.right b
  have su := smallOf A r.nl (AddSeed.pad line.payload (by decide)) r.payload (by decide)
  have choose : (g x = g X ∧ g y = g Z) ∨ (g x = g Y ∧ g y = g W) :=
    sel.imp (And.imp (congrArg g) (congrArg g)) (And.imp (congrArg g) (congrArg g))
  obtain ⟨st,sp⟩ : Trail.Small Δ L (g x) (2^230) ∧ Trail.Small Δ L (g y) (2^230) := by
    rcases choose with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact ⟨sx,sz⟩
    · rw [a,b]; exact ⟨sy,sw⟩
  refine ⟨g X,g Y,g Z,g W,⟨st,so,su,sp,sx,sy,sz,sw⟩,?_⟩
  exact askForm (f:=g ∘ f) A read name line.label a.right line.payload
    (AddSeed.pad no (by decide)) (AddSeed.pad lit (by decide)) choose

/-- Both substitutions use the *same* value and hence the same extension
of the original assignment. The left comparison is applied backwards
and the right comparison forwards. -/
theorem fromSubstitute {ps : List (HF.Formula 5)} (sub : Special.Substitute ps) :
    Transfer ps := by
  intro n Γ f e paid test tag X Y Z W h v hx hy
  obtain ⟨_,_,_,⟨_,_,nx,ny,_⟩,forms⟩ := parse h
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have ux := Term.outputLive (Refl.terms e) live (pad nx (by decide)) hx
  refine pad (Term.atExtension (d:=Special.transferCost+64) (decoderGround.map e) live ux
    (by simp only [depth,satDepth];decide) ?_) (by decide)
  intro m Δ g ext τ b pair tr
  rw [rename, MP.satMap, MP.satMap]
  have ie := Force.comp e ext
  have name := mapLit ext tag
  have read := h.map ext
  have vx := carry ext hx
  have vy := carry ext hy
  rw [Term.tripleMap] at vx vy
  have arg := MP.numMap ext (Special.annotation e)
  have left := sub (f:=g ∘ f) ie (paid.map ext) (test.map ext)
    (g X) _ (g Z) (g v) τ (termQuery read name (.inl rfl))
    (formQuery read name (.inl ⟨rfl,rfl⟩))
    (pad (MP.numMap ext nx) (by decide)) arg (MP.numMap ext forms.left) vx b pair tr
  have right := sub (f:=g ∘ f) ie (paid.map ext) (test.map ext)
    (g Y) _ (g W) (g v) τ (termQuery read name (.inr rfl))
    (formQuery read name (.inr ⟨rfl,rfl⟩))
    (pad (MP.numMap ext ny) (by decide)) arg (MP.numMap ext forms.right) vy b pair tr
  let P := sat (g (f (site 2))) (g (f (site 3))) (g Z) (g (f 9))
  have val := ap (extra P right.1) (ap (extra P left.2) (get (d:=0) List.mem_cons_self))
  exact pad (Recognize.close (p:=P) (by rw [satDepth];decide)
    (by rw [satDepth];decide) val) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
