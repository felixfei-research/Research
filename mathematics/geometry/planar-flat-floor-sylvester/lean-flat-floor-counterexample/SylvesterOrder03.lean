import SylvesterOrderBase
import SylvesterBatch03
namespace Sylvester
set_option maxRecDepth 12000
theorem order03 : certified 21936 26077 batch03 := by
  constructor <;> decide +kernel
theorem len03 : batch03.length = 512 := by decide +kernel
end Sylvester
