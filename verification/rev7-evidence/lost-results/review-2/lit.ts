import { Schema as S } from "effect"
class Charge extends S.Class<Charge>("Charge")({ id: S.String, amount: S.Number }) {}
export const closure = (): Charge => ({ id: "a", amount: 1 })
const Loose = S.Union([S.Struct({ status: S.String }), S.Struct({ status: S.String, chargeId: S.String })])
export const closure2 = (): typeof Loose.Type => ({ status: "ok", chargeId: "ch_1" })
