import TimeTravelZF.TripAgreementProofTreeStorePairs

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace NumericLift
open Cert.Vault.Correspondence (agreement)
open Track.Batch
open Library.Encode Source.Quote

/-- The target syntax is fixed by the library site. Only evidence,
saved packets and the target frame vary at execution. -/
def rebuild (A : F) (v x c : Term n) : Term n :=
  let h := header (val (form A)) x v (pointer c)
  match A with
  | .conj B D => node h (rebuild B v (lhs x) (lhs c)) (rebuild D v (rhs x) (rhs c))
  | .ex B => node h (rebuild B (Env.extended false v (lhs x)) (rhs x) (lhs c)) .zero
  | .exN B => node h (rebuild B (Env.extended true v (lhs x)) (rhs x) (lhs c)) .zero
  | _ => node h .zero .zero

def samePacket (A : F) (v x c : Term n) :
    Proof Δ (.eq (pointer (rebuild A v x c)) (pointer c)) := by
  cases A <;> exact packetEq _ _ _ _ _ _

def castHead (ef : Proof Δ (.eq g f)) (ex : Proof Δ (.eq t x))
    (old : Proof Δ (valid N p s log y f x (node (header f x y z) a b))) :
    Proof Δ (valid N p s log y g t (node (header g t y z) a b)) :=
  Path.changeCert (mapTwo .nodeCode
    (mapTwo .pairCode ef (mapTwo .pairCode ex (.refl _))) (.refl _))
    (relabel (.refl _) ef.symmEq ex.symmEq old)

def castLink (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (link : Proof Δ (agreement y v f g)) : Proof Δ (agreement y v a b) :=
  (Cert.Vault.Frozen.codeEq (.refl (Env.nums y)) ef.symmEq).eqTrans
    (link.eqTrans (Cert.Vault.Frozen.codeEq (.refl (Env.nums v)) eg))

def extendObjects (num : Bool) (t : Term n) (e : Proof Δ (.eq (Env.obj y) (Env.obj v))) :
    Proof Δ (.eq (Env.obj (Env.extended num y t)) (Env.obj (Env.extended num v t))) := by
  refine (Proof.conjLeft (Env.extendEq num y t)).eqTrans
    (Proof.eqTrans ?_ (Proof.conjLeft (Env.extendEq num v t)).symmEq)
  cases num
  · exact mapTwo .nodeCode (.refl _) e
  · exact e

def terminal (j : Nat) (small : j < 9) (P : Program 2) :
    Proof Δ (Cert.terminalTag (val (Lowering.fixed j P))) := by
  have h := (mapOne .leftCode (mapOne .pred (Library.Encode.tag j (ident (Δ := Δ) P)))).eqTrans
    (headEq _ _)
  exact .conjIntro (.impIntro (.impElim (Anchor.distinct j 9 (by omega))
    ((PRA.under _ h.symmEq).eqTrans assumeEq))) (.conjIntro
      (.impIntro (.impElim (Anchor.distinct j 10 (by omega)) ((PRA.under _ h.symmEq).eqTrans assumeEq)))
      (.impIntro (.impElim (Anchor.distinct j 11 (by omega)) ((PRA.under _ h.symmEq).eqTrans assumeEq))))

def atomic (A : F) (σ : Nat → Num)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form A)) (val (form (A.substN σ)))))
    (old : Proof Δ (valid N p s log y (val (form A)) x c))
    (small : Proof Δ (Cert.terminalTag (val (form (A.substN σ))))) :
    let f := val (form (A.substN σ))
    Proof Δ (valid N p s log v f x (node (header f x v (pointer c)) .zero .zero)) := by
  have row := transform (Signature.numbers A σ) link (fun tag => Numerical.body A σ tag)
    (ProofTree.active old)
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl v) e.symmEq))))
  exact leaf ((mapTwo testAt (.refl _) base).eqTrans row) small
end NumericLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
