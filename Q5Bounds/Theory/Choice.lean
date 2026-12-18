import Q5Bounds.Theory.WholenessProof

/-! Choice in the pure language of sets. A family of pairwise disjoint
nonempty sets has a transversal meeting each member in exactly one point. -/

namespace LaverWA0.WholenessProof

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

private def ex {n} (p : HF.Formula (n+1)) : HF.Formula n :=
  .imp (.all (.imp p .bot)) .bot

private def andF {n} (p q : HF.Formula n) : HF.Formula n :=
  .imp (.imp p (.imp q .bot)) .bot

/-- The formulas with one free variable take the family as their argument. -/
private def nonemptyMembers : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (.mem 0 1)))

private def pairwiseDisjoint : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 2)
    (.all (.imp (.mem 0 2) (.imp (.mem 0 1) (.eq 2 1)))))))

private def hasTransversal : HF.Formula 1 :=
  ex (.all (.imp (.mem 0 2) (ex (andF (.mem 0 1) (andF (.mem 0 2)
    (.all (.imp (.mem 0 2) (.imp (.mem 0 3) (.eq 0 1)))))))))

def choiceFormula : HF.Formula 0 :=
  .all (.imp nonemptyMembers (.imp pairwiseDisjoint hasTransversal))

def choice : Sentence lang := pureSentence choiceFormula

end LaverWA0.WholenessProof
