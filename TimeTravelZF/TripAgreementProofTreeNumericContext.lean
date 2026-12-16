import TimeTravelZF.TripAgreementProofTreeNumericProof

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

open Context (usable checks)
variable {ctx xs cs ms stack trees ann refs : Term n}

def liftOne (a : Term n) (A : F)
    (old : Proof Δ (usable N p s log y (val (form A)) x c)) :
    let v := Env.extended true y a
    Proof Δ (usable N p s log v (val (form A.liftN)) x
      (rebuild A.liftN v x (Reframe.run y c))) := by
  have link : Proof Δ (Cert.Vault.Correspondence.agreement (Env.extended true y a) y
      (val (form A.liftN)) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.numberLift y a A).eqTrans
      (Library.Partial.Walk.codeEq _ _).symmEq)
  exact Context.useExact (correct A nextVar (Proof.conjLeft (Env.extendEq true y a)).symmEq
    link.symmEq (Reframe.exactFrame old))

def mappedTrees (op : F → F) (y v xs cs : Term n) : Ctx → Term n
  | [] => cs
  | A :: Γ => push (rebuild (op A) v (hd xs) (Reframe.run y (hd cs)))
      (mappedTrees op y v (tl xs) (tl cs) Γ)

def mapRows {xs cs ms : Term n} (op : F → F) (v : Term n)
    (step : ∀ (A : F) ⦃x c : Term n⦄, Proof Δ (usable N p s log y (val (form A)) x c) →
      Proof Δ (usable N p s log v (val (form (op A))) x (rebuild (op A) v x (Reframe.run y c))))
    (Γ : Ctx)
    (old : Proof Δ (checks N p s log y (val (Library.Encode.env Γ)) xs cs))
    (link : Proof Δ (Context.linked (val (Library.Encode.env Γ)) cs ms)) :
    let h := val (Library.Encode.env (Γ.map op))
    let next := mappedTrees op y v xs cs Γ
    Proof Δ (.conj (checks N p s log v h xs next) (Context.linked h next ms)) := by
  match Γ with
  | [] =>
    have e := (mapOne Lists.size (Library.Encode.zero (Δ := Δ))).eqTrans sizeNil
    exact .conjIntro (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo (Inputs.check (Inputs.inspect Context.test)) e (.refl _)).eqTrans (Inputs.empty _ _)))) link
  | A :: rest =>
    have eg := Library.Encode.cons (ident (Δ := Δ) (form A)) (ident (Library.Encode.env rest))
    have eh := Library.Encode.cons (ident (Δ := Δ) (form (op A))) (ident (Library.Encode.env (rest.map op)))
    have base := Cert.Vault.Rows.rewrite eg (.refl _) (.refl _) old
    have pkt := Cert.Vault.Rows.rewrite eg (.refl _) (.refl _) link
    have ex := Cert.Vault.Rows.decompose (Proof.conjLeft base)
    have ec := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have em := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight pkt))
    have parts := Cert.Vault.Rows.rewrite (.refl _) ex ec base
    have packets := Cert.Vault.Rows.rewrite (.refl _) ec em pkt
    have head := Context.take (Store.headRow parts)
    have eq := Context.mirrorRead (Store.headRow packets)
    have tail := mapRows op v step rest (Cert.Vault.Rows.tail parts) (Cert.Vault.Rows.tail packets)
    have ptr := (samePacket (op A) v (hd xs) (Reframe.run y (hd cs))).eqTrans
      ((Reframe.samePacket y (Proof.conjLeft head)).eqTrans eq)
    exact .conjIntro (Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
      (Context.add (.conjLeft tail) (step A head)))
      (Cert.Vault.Rows.rewrite eh.symmEq (.refl _) em.symmEq (Context.linkedAdd (.conjRight tail) ptr _))
termination_by structural Γ

def lifted (y a xs cs : Term n) := mappedTrees F.liftN y (Env.extended true y a) xs cs

def atNumber {Γ : Ctx} (a : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (Store.state N p s log stack trees (Env.extended true y a)
      (val (Library.Encode.env (Γ.map F.liftN))) xs ann refs ms (lifted y a xs cs Γ)) :=
  .conjIntro (Pages.atNumber a same (.conjLeft old)) (.conjIntro (.conjLeft (.conjRight old))
    (mapRows F.liftN (Env.extended true y a) (fun A ⦃_ _⦄ h => liftOne a A h) Γ (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old))
      (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (.conjRight (.conjRight (.conjRight old))))))
end NumericLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
