import TimeTravelZF.TreeUnpack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def unpackStack (p d g t : Term n) :=
  push (frame (rightScript p) d (push (firstParam p) (push (leftScript p) g))) t

def unpackFacts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 5) (atFrame k p d g) t))) :
    Proof Δ (.conj (present g (sourceJoin (firstParam p) (leftScript p)))
      (.eq (.binary (checkerBranches 5) (atFrame k p d g) t)
        (.unary .succ (unpackStack p d g t)))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) (firstParam p)) := headParam _ _ _ _ _
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := unaryComp .rightCode _ xs param
  have b := unaryComp .leftCode _ xs scripts
  have l := frameBuild (unaryComp .rightCode _ xs scripts) depth
    (binaryComp .nodeCode _ _ xs a (binaryComp .nodeCode _ _ xs b c))
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have joined := fixedEq 3 (binaryComp .pairCode _ _ xs a b)
  have gated := guardValue (binaryComp .contextMember _ _ xs c joined) stack
  have test := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs b)
    (.equation (.zero xs)) gated
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) test
  have first := eq.eqTrans (passLive (needLive (liveEq eq live)))
  have second := first.eqTrans (passLive (needLive (liveEq first live)))
  have h := guardFacts (liveEq second live)
  exact .conjIntro (.conjLeft h) (second.eqTrans (.conjRight h))

def normalizedUnpack {q : Program 3} (path : Includes unpackRule q) (make : Program 3) :
    Constructor 5 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have facts := unpackFacts (.numeral 5) p d g t live
    have frames : Proof Γ (checked (guarded (normalized q)) (unpackStack p d g t) a b) :=
      (mapThree (check (guarded (normalized q))) (Proof.conjRight facts).symmEq
        (.refl a) (.refl b)).eqTrans ok
    have first := Script.Scan.pop (guarded (normalized q)) frames
    have mem := Proof.conjLeft facts
    have parts := joinScope (memberScope scope mem)
    have child := readNormalized (scopeCons (.conjLeft parts) (scopeCons (.conjRight parts) scope))
      first.row
    have target := memTransport (.refl _) (renderJoin (firstParam p) (leftScript p)).symmEq
      (translateMember mem)
    have context := translatePair (Δ := Γ) (firstParam p) (leftScript p) g
    have out := (mapOne lowerCode (sourceBinaryEq (Δ := Γ) 1 3 (firstParam p) (leftScript p)
      g (hd a) .zero)).eqTrans (lowerPass 3 (by decide) _ _ _)
    exact (normalizedEq q (.binary .nodeCode (.numeral 5) p) d g _ _).eqTrans
      (transport out (.refl _) (unpackIntro path target (transport (.refl _) context.symmEq child)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
