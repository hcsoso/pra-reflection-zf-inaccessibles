import TimeTravelZF.BoundaryTITransferCut
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement
variable {n : Nat} {Δ : List (Formula n)} {q : Program 3} {d g r : Term n}

open Theory.Compile
variable {m : Nat} {ys : Fin m → Term n} {U V : Program m}

def Book.program (b : Book) (U V : Program m) :=
  let a := constantP m (Source.Quote.form b.bad)
  let raw := constantP m (Source.Quote.addr b.closed.proof [b.bad])
  cutP a U (keepP (nodeCode.apply₂ a (.zero m)) (nodeCode.apply₂ a U)
    (lowerCode.apply₁ raw)) V

def Book.programEq (b : Book) (u : Proof Δ (.eq (.app U ys) g))
    (v : Proof Δ (.eq (.app V ys) r)) :
    Proof Δ (.eq (.app (b.program U V) ys) (b.insert g r)) := by
  have a := constPAt (Δ := Δ) (Source.Quote.form b.bad) ys
  have child := unaryComp lowerCode _ ys
    (constPAt (Δ := Δ) (Source.Quote.addr b.closed.proof [b.bad]) ys)
  exact buildCell 3 (fixedEq 2 a) u
    (keepAt (binaryComp .nodeCode _ (.zero m) ys a (.equation (.zero ys)))
      (binaryComp .nodeCode _ _ ys a u) child) v

def assumeAll (g : Term n) : List Book → Term n
  | [] => g
  | b :: bs => assumeAll (deniedCtx (ClosedUse.form b.bad) g) bs

def compile (U V : Program m) : List Book → Program m
  | [] => V
  | b :: bs =>
    let a := constantP m (Source.Quote.form b.bad)
    b.program U (compile (nodeCode.apply₂ (Lowering.fixed 8 a) U) V bs)

def Contains (q : Program 3) (bs : List Book) :=
  ∀ i : Fin bs.length, Includes (ClosedUse.rule (bs.get i).closed) q

def run {U : Program m} (bs : List Book) {g : Term n}
    (rules : Contains q bs) (cut : Includes cutRule q)
    (u : Proof Δ (.eq (.app U ys) g))
    (base : Proof Δ (checked q d (.app V ys) (assumeAll g bs))) :
    Proof Δ (checked q d (.app (compile U V bs) ys) g) := by
  match bs with
  | [] => exact base
  | b :: bs =>
    have e := constPAt (Δ := Δ) (Source.Quote.form b.bad) ys
    have next := binaryComp .nodeCode _ _ ys (fixedEq 8 e) u
    have rhs := run (g := deniedCtx (ClosedUse.form b.bad) g) bs
      (fun i => rules i.succ) cut next base
    have both := b.cut (rules ⟨0, Nat.succ_pos _⟩) cut rhs
    have code := b.programEq u (Proof.refl (.app
      (compile (nodeCode.apply₂ (Lowering.fixed 8 (constantP m (Source.Quote.form b.bad))) U) V bs) ys))
    exact .conjIntro (transport code (.refl _) (.conjLeft both))
      (WidthScan.change code.symmEq (.refl _) (.conjRight both))
termination_by structural bs

end TimeTravelZF.Inaccessible.Induction.Transfer
